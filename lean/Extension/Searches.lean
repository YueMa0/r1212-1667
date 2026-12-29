module
public import Extension.KR4_0
public import Extension.KR4_1
public import Extension.KR4_2
public import Extension.KR4_3
public import Extension.KR4_4
public import Extension.KR4_5
public import Extension.KR1_0
public import Extension.KR1_1
public import Extension.KR1_2
public import Extension.KR1_3
public import Extension.KR1_4
public import Extension.KR1_5
public import Extension.KR1_6
public import Extension.KB4_0
public import Extension.KB4_1
public import Extension.KB4_2
public import Extension.KB4_3
public import Extension.KB1_0
public import Extension.KB1_1
public import Extension.KB1_2
public import Extension.KB1_3

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 3000

namespace RamseyIncrement.Extension

theorem allR : listR.all (Fast.noClique (rowC true) 8) = true := by
  simp only [listR, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨R4_0, R4_1, R4_2, R4_3, R4_4, R4_5, R4_6, R4_7, R4_8, R4_9, R4_10, R4_11, R4_12, R4_13, R4_14, R4_15, R4_16, R4_17, R4_18, R4_19, R4_20, R4_21, R4_22, R4_23, R4_24, R4_25, R4_26, R4_27, R4_28, R4_29, R4_30, R4_31, R4_32, R4_33, R4_34, R4_35, R4_36, R4_37, R4_38, R4_39, R4_40, R4_41, R4_42, R4_43, R4_44, R4_45, R4_46, R4_47, R4_48, R4_49, R4_50, R4_51, True.intro⟩

theorem allB : listB.all (Fast.noClique (rowC false) 8) = true := by
  simp only [listB, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨B4_0, B4_1, B4_2, B4_3, B4_4, B4_5, B4_6, B4_7, B4_8, B4_9, B4_10, B4_11, B4_12, B4_13, B4_14, B4_15, B4_16, B4_17, B4_18, B4_19, B4_20, B4_21, B4_22, B4_23, B4_24, B4_25, B4_26, B4_27, B4_28, B4_29, B4_30, True.intro⟩


end RamseyIncrement.Extension
