; ModuleID = 'aid.ll'
source_filename = "aid.ll"
target datalayout = "e-m:e-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "aarch64-unknown-none-elf"

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite)
define range(i32 0, 2) i32 @transform(ptr nocapture readonly %p0, ptr nocapture readonly %p1, ptr noalias nocapture writeonly %p2) local_unnamed_addr #0 {
entry:
  %v2 = load i32, ptr %p0, align 4
  %v3 = icmp ult i32 %v2, 256
  br i1 %v3, label %b1, label %common.ret

common.ret:                                       ; preds = %b21, %b19, %b17, %b15, %b13, %b11, %b9, %b7, %b5, %b3, %b1, %entry, %b23
  %common.ret.op = phi i32 [ 0, %b23 ], [ 1, %entry ], [ 1, %b1 ], [ 1, %b3 ], [ 1, %b5 ], [ 1, %b7 ], [ 1, %b9 ], [ 1, %b11 ], [ 1, %b13 ], [ 1, %b15 ], [ 1, %b17 ], [ 1, %b19 ], [ 1, %b21 ]
  ret i32 %common.ret.op

b1:                                               ; preds = %entry
  %v4 = getelementptr i8, ptr %p0, i64 4
  %v5 = load i32, ptr %v4, align 4
  %v6 = icmp ult i32 %v5, 256
  br i1 %v6, label %b3, label %common.ret

b3:                                               ; preds = %b1
  %v7 = getelementptr i8, ptr %p0, i64 8
  %v8 = load i32, ptr %v7, align 4
  %v9 = icmp ult i32 %v8, 256
  br i1 %v9, label %b5, label %common.ret

b5:                                               ; preds = %b3
  %v11 = load i32, ptr %p1, align 4
  %v12 = icmp ult i32 %v11, 256
  br i1 %v12, label %b7, label %common.ret

b7:                                               ; preds = %b5
  %v13 = getelementptr i8, ptr %p1, i64 4
  %v14 = load i32, ptr %v13, align 4
  %v15 = icmp ult i32 %v14, 256
  br i1 %v15, label %b9, label %common.ret

b9:                                               ; preds = %b7
  %v16 = getelementptr i8, ptr %p1, i64 8
  %v17 = load i32, ptr %v16, align 4
  %v18 = icmp ult i32 %v17, 256
  br i1 %v18, label %b11, label %common.ret

b11:                                              ; preds = %b9
  %v19 = getelementptr i8, ptr %p1, i64 12
  %v20 = load i32, ptr %v19, align 4
  %v21 = icmp ult i32 %v20, 256
  br i1 %v21, label %b13, label %common.ret

b13:                                              ; preds = %b11
  %v22 = getelementptr i8, ptr %p1, i64 16
  %v23 = load i32, ptr %v22, align 4
  %v24 = icmp ult i32 %v23, 256
  br i1 %v24, label %b15, label %common.ret

b15:                                              ; preds = %b13
  %v25 = getelementptr i8, ptr %p1, i64 20
  %v26 = load i32, ptr %v25, align 4
  %v27 = icmp ult i32 %v26, 256
  br i1 %v27, label %b17, label %common.ret

b17:                                              ; preds = %b15
  %v28 = getelementptr i8, ptr %p1, i64 24
  %v29 = load i32, ptr %v28, align 4
  %v30 = icmp ult i32 %v29, 256
  br i1 %v30, label %b19, label %common.ret

b19:                                              ; preds = %b17
  %v31 = getelementptr i8, ptr %p1, i64 28
  %v32 = load i32, ptr %v31, align 4
  %v33 = icmp ult i32 %v32, 256
  br i1 %v33, label %b21, label %common.ret

b21:                                              ; preds = %b19
  %v34 = getelementptr i8, ptr %p1, i64 32
  %v35 = load i32, ptr %v34, align 4
  %v36 = icmp ult i32 %v35, 256
  br i1 %v36, label %b23, label %common.ret

b23:                                              ; preds = %b21
  %v37 = mul nuw nsw i32 %v11, %v2
  %v38 = mul nuw nsw i32 %v20, %v5
  %v39 = mul nuw nsw i32 %v29, %v8
  %v40 = add nuw nsw i32 %v38, %v37
  %v41 = add nuw nsw i32 %v40, %v39
  store i32 %v41, ptr %p2, align 4
  %v43 = mul nuw nsw i32 %v14, %v2
  %v44 = mul nuw nsw i32 %v23, %v5
  %v45 = mul nuw nsw i32 %v32, %v8
  %v46 = add nuw nsw i32 %v44, %v43
  %v47 = add nuw nsw i32 %v46, %v45
  %v48 = getelementptr i8, ptr %p2, i64 4
  store i32 %v47, ptr %v48, align 4
  %v49 = mul nuw nsw i32 %v17, %v2
  %v50 = mul nuw nsw i32 %v26, %v5
  %v51 = mul nuw nsw i32 %v35, %v8
  %v52 = add nuw nsw i32 %v50, %v49
  %v53 = add nuw nsw i32 %v52, %v51
  %v54 = getelementptr i8, ptr %p2, i64 8
  store i32 %v53, ptr %v54, align 4
  br label %common.ret
}

attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: readwrite) "no-jump-tables"="true" }
