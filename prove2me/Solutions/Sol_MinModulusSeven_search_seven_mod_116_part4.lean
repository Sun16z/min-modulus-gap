import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P4_c0 : checkUnit 116 55 8 9 37 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P4_c1 : checkUnit 116 55 8 38 115 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P4_c2 : checkUnit 116 55 9 10 75 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P4_c3 : checkUnit 116 55 9 76 115 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P4_c4 : checkUnitRange 116 55 10 10 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P4_c5 : checkUnitRange 116 55 11 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P4_c6 : checkUnitRange 116 55 12 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P4_c7 : checkUnitRange 116 55 16 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P4_c8 : checkUnitRange 116 55 27 114 = true := by decide +kernel

theorem solution :
    checkUnit 116 55 8 9 37 = true ∧
    checkUnit 116 55 8 38 115 = true ∧
    checkUnit 116 55 9 10 75 = true ∧
    checkUnit 116 55 9 76 115 = true ∧
    checkUnitRange 116 55 10 10 = true ∧
    checkUnitRange 116 55 11 11 = true ∧
    checkUnitRange 116 55 12 15 = true ∧
    checkUnitRange 116 55 16 26 = true ∧
    checkUnitRange 116 55 27 114 = true :=
  ⟨MinModulusSeven.Cert116.P4_c0, MinModulusSeven.Cert116.P4_c1, MinModulusSeven.Cert116.P4_c2, MinModulusSeven.Cert116.P4_c3, MinModulusSeven.Cert116.P4_c4, MinModulusSeven.Cert116.P4_c5, MinModulusSeven.Cert116.P4_c6, MinModulusSeven.Cert116.P4_c7, MinModulusSeven.Cert116.P4_c8⟩
