import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P1_c0 : checkUnit 116 55 3 33 40 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P1_c1 : checkUnit 116 55 3 41 55 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P1_c2 : checkUnit 116 55 3 56 75 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P1_c3 : checkUnit 116 55 3 76 115 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P1_c4 : checkUnit 116 55 4 5 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P1_c5 : checkUnit 116 55 4 12 16 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P1_c6 : checkUnit 116 55 4 17 23 = true := by decide +kernel

theorem solution :
    checkUnit 116 55 3 33 40 = true ∧
    checkUnit 116 55 3 41 55 = true ∧
    checkUnit 116 55 3 56 75 = true ∧
    checkUnit 116 55 3 76 115 = true ∧
    checkUnit 116 55 4 5 11 = true ∧
    checkUnit 116 55 4 12 16 = true ∧
    checkUnit 116 55 4 17 23 = true :=
  ⟨MinModulusSeven.Cert116.P1_c0, MinModulusSeven.Cert116.P1_c1, MinModulusSeven.Cert116.P1_c2, MinModulusSeven.Cert116.P1_c3, MinModulusSeven.Cert116.P1_c4, MinModulusSeven.Cert116.P1_c5, MinModulusSeven.Cert116.P1_c6⟩
