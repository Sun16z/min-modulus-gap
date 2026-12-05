import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P2_c0 : checkUnit 116 55 4 24 32 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P2_c1 : checkUnit 116 55 4 33 46 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P2_c2 : checkUnit 116 55 4 47 81 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P2_c3 : checkUnit 116 55 4 82 115 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P2_c4 : checkUnit 116 55 5 6 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P2_c5 : checkUnit 116 55 5 13 23 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P2_c6 : checkUnit 116 55 5 24 37 = true := by decide +kernel

theorem solution :
    checkUnit 116 55 4 24 32 = true ∧
    checkUnit 116 55 4 33 46 = true ∧
    checkUnit 116 55 4 47 81 = true ∧
    checkUnit 116 55 4 82 115 = true ∧
    checkUnit 116 55 5 6 12 = true ∧
    checkUnit 116 55 5 13 23 = true ∧
    checkUnit 116 55 5 24 37 = true :=
  ⟨MinModulusSeven.Cert116.P2_c0, MinModulusSeven.Cert116.P2_c1, MinModulusSeven.Cert116.P2_c2, MinModulusSeven.Cert116.P2_c3, MinModulusSeven.Cert116.P2_c4, MinModulusSeven.Cert116.P2_c5, MinModulusSeven.Cert116.P2_c6⟩
