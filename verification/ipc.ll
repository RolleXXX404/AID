define i64 @ipc_extra(i64 %p0) {
entry:
  %v1 = lshr i64 %p0, 16
  %v2 = and i64 %v1, 15
  %v3 = lshr i64 %p0, 20
  %v4 = and i64 %v3, 7
  %v5 = icmp ule i64 %v4, 4
  br i1 %v5, label %b1, label %b2
b2:
  ret i64 18446744073709551615
b1:
  %v6 = add i64 %v2, %v4
  %v7 = icmp ule i64 %v6, 7
  br i1 %v7, label %b3, label %b4
b4:
  ret i64 18446744073709551615
b3:
  %v8 = lshr i64 %p0, 23
  %v9 = and i64 %v8, 255
  %v10 = lshr i64 %p0, 31
  %v11 = and i64 %v10, 1
  %v12 = icmp eq i64 %v11, 1
  br i1 %v12, label %b5, label %b6
b5:
  %v13 = add i64 %v9, 1
  ret i64 %v13
b6:
  %v14 = icmp eq i64 %v9, 0
  br i1 %v14, label %b7, label %b8
b8:
  ret i64 18446744073709551615
b7:
  ret i64 0
}
