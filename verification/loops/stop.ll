define signext i32 @stamp(ptr %data, i32 signext %stop) {
entry:
  br label %header
header:
  %i = phi i32 [ 0, %entry ], [ %next, %body ]
  %go = icmp ne i32 %i, %stop
  br i1 %go, label %body, label %break
break:
  ret i32 %i
body:
  %dst = getelementptr i32, ptr %data, i32 %i
  store i32 %i, ptr %dst, align 4
  %next = add nuw i32 %i, 1
  %more = icmp ult i32 %next, 24
  br i1 %more, label %header, label %complete, !llvm.loop !2
complete:
  ret i32 24
}
!0 = !{!"llvm.loop.unroll.disable"}
!1 = !{!"llvm.loop.vectorize.enable", i1 false}
!2 = distinct !{!2, !0, !1}
