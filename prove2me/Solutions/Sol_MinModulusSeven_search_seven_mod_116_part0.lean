import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P0_c0 : checkUnitRange 116 55 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P0_c1 : checkUnit 116 55 3 4 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P0_c2 : checkUnit 116 55 3 9 10 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P0_c3 : checkUnit 116 55 3 11 13 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P0_c4 : checkUnit 116 55 3 14 17 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P0_c5 : checkUnit 116 55 3 18 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P0_c6 : checkUnit 116 55 3 22 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P0_c7 : checkUnit 116 55 3 27 32 = true := by decide +kernel

theorem solution :
    checkUnitRange 116 55 2 2 = true ∧
    checkUnit 116 55 3 4 8 = true ∧
    checkUnit 116 55 3 9 10 = true ∧
    checkUnit 116 55 3 11 13 = true ∧
    checkUnit 116 55 3 14 17 = true ∧
    checkUnit 116 55 3 18 21 = true ∧
    checkUnit 116 55 3 22 26 = true ∧
    checkUnit 116 55 3 27 32 = true :=
  ⟨MinModulusSeven.Cert116.P0_c0, MinModulusSeven.Cert116.P0_c1, MinModulusSeven.Cert116.P0_c2, MinModulusSeven.Cert116.P0_c3, MinModulusSeven.Cert116.P0_c4, MinModulusSeven.Cert116.P0_c5, MinModulusSeven.Cert116.P0_c6, MinModulusSeven.Cert116.P0_c7⟩
