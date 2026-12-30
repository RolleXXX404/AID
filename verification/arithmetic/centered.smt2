; A pressure sample is a signed 24-bit integer x or an unsigned word x + 2^23.
; Algebraic checks only. The test driver binds these laws to two compiled implementations.
(set-logic QF_BV)
(set-option :timeout 5000)
(define-sort I () (_ BitVec 32))
(define-fun Z () I #x00800000)
(define-fun M () I #x00ffffff)
(define-fun lo () I #xff800000)
(define-fun hi () I #x007fffff)
(define-fun zero () I #x00000000)
(define-fun one () I #x00000001)
(define-fun two () I #x00000002)
(define-fun three () I #x00000003)
(define-fun within ((v I) (a I) (b I)) Bool (and (bvsle a v) (bvsle v b)))
(define-fun clamp ((x I)) I (ite (bvslt x lo) lo (ite (bvsgt x hi) hi x)))
(define-fun encode ((x I)) I (bvadd x Z))
(declare-const past I)
(assert (within past lo hi))

; The coefficient sum is 8. This overapproximates every admissible stencil.
(declare-const total I)
(assert (within total #xfc000000 #x03fffff8))
(define-fun t () I (bvadd total #x04000000))
(define-fun parity () I (bvand (bvlshr t two) one))
(define-fun rounded () I (bvlshr (bvadd t (bvadd one parity)) two))
(define-fun delta () I (bvsub rounded (encode past)))
(define-fun old () I
    (ite (bvult rounded (encode past)) zero (ite (bvugt delta M) M delta)))
(define-fun base () I (bvashr total two))
(define-fun r () I (bvand total three))
(define-fun round_up () Bool
    (or (bvugt r two) (and (= r two) (= (bvand base one) one))))
(define-fun even () I (ite round_up (bvadd base one) base))
(define-fun sample ((v I)) I (encode (clamp (bvsub v past))))
(define-fun fast () I (bvadd base (bvashr (bvadd r (bvadd one (bvand base one))) two)))
(push 1)
(assert (or (distinct even fast) (not (within (bvsub even past) #xfe800000 #x017fffff))
            (distinct (sample even) old)))
(check-sat)
(pop 1)
; Replacing the nearest-even shift by floor is observable.
(push 1)
(assert (and (= r two) (distinct (sample base) old)))
(check-sat)
(pop 1)

; For any signed difference d of two samples and truncating division by 3,
; d = 3*q + rem, |q| <= 5592405 and |rem| <= 2. Admitting both signs of rem
; for every q includes all legal pairs and some unreachable combinations.
(declare-const q I)
(declare-const rem I)
(assert (within q (bvneg #x00555555) #x00555555))
(assert (within rem (bvneg two) two))
(define-fun d () I (bvadd (bvmul three q) rem))
(assert (within d (bvneg M) M))
(define-fun adjusted () I
    (ite (= rem two) (bvadd q one) (ite (= rem (bvneg two)) (bvsub q one) q)))
; First establish the residual is a valid remainder of the floor quotient,
; with an intermediate inside the bounds of the 24-bit saturation.
(define-fun residue ((v I)) I (bvsub (bvadd d one) (bvmul three v)))
(push 1)
(assert (or (not (within (bvadd past adjusted) #xff000000 #x00ffffff))
            (bvuge (residue adjusted) three)))
(check-sat-using (then (using-params simplify :som true) solve-eqs qfbv))
(pop 1)
(push 1)
(assert (and (= past zero) (= rem two) (bvuge (residue q) three)
             (distinct (clamp (bvadd past q)) (clamp (bvadd past adjusted)))))
(check-sat)
(pop 1)

; Distributivity in the word domain. The numerator and 3*encoded are
; within [-50331648, 75497474] by the bounds above.
(define-fun num () I (bvadd (bvmul three (encode past)) (bvadd d one)))
(push 1)
(assert (distinct num (bvadd (bvmul three (encode (bvadd past adjusted))) (residue adjusted))))
(check-sat-using (then (using-params simplify :som true) solve-eqs qfbv))
(pop 1)

; The preceding result can serve as Q, and residue as R, in 3*(Q+Z)+R.
; All values 0 <= R < 3 are covered. Check the visible rails independently.
(declare-const Q I)
(declare-const R I)
(assert (within Q #xff000000 #x00ffffff))
(assert (bvult R three))
(define-fun numerator () I (bvadd (bvmul three (encode Q)) R))
(define-fun original () I
    (ite (bvslt numerator zero) zero (ite (bvsgt (encode Q) M) M (encode Q))))
(push 1)
(assert (distinct (encode (clamp Q)) original))
(check-sat)
(pop 1)
; Moving a rail by a single unit must be detectable.
(push 1)
(assert (and (bvsgt Q hi) (distinct original (bvsub M one))))
(check-sat)
(pop 1)
