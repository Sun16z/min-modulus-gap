import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P3_c0 : checkUnit 116 55 5 38 80 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P3_c1 : checkUnit 116 55 5 81 115 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P3_c2 : checkUnit 116 55 6 7 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P3_c3 : checkUnit 116 55 6 22 44 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P3_c4 : checkUnit 116 55 6 45 115 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P3_c5 : checkUnit 116 55 7 8 28 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P3_c6 : checkUnit 116 55 7 29 115 = true := by decide +kernel

theorem solution :
    checkUnit 116 55 5 38 80 = true ∧
    checkUnit 116 55 5 81 115 = true ∧
    checkUnit 116 55 6 7 21 = true ∧
    checkUnit 116 55 6 22 44 = true ∧
    checkUnit 116 55 6 45 115 = true ∧
    checkUnit 116 55 7 8 28 = true ∧
    checkUnit 116 55 7 29 115 = true :=
  ⟨MinModulusSeven.Cert116.P3_c0, MinModulusSeven.Cert116.P3_c1, MinModulusSeven.Cert116.P3_c2, MinModulusSeven.Cert116.P3_c3, MinModulusSeven.Cert116.P3_c4, MinModulusSeven.Cert116.P3_c5, MinModulusSeven.Cert116.P3_c6⟩
