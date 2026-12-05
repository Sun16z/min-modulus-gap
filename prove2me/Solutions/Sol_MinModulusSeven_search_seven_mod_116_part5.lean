import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P5_c0 : checkRoot 116 2 3 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P5_c1 : checkRoot 116 2 10 13 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P5_c2 : checkRoot 116 2 14 19 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P5_c3 : checkRoot 116 2 20 27 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P5_c4 : checkRoot 116 2 28 37 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P5_c5 : checkRoot 116 2 38 57 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P5_c6 : checkRoot 116 2 58 115 = true := by decide +kernel

theorem solution :
    checkRoot 116 2 3 9 = true ∧
    checkRoot 116 2 10 13 = true ∧
    checkRoot 116 2 14 19 = true ∧
    checkRoot 116 2 20 27 = true ∧
    checkRoot 116 2 28 37 = true ∧
    checkRoot 116 2 38 57 = true ∧
    checkRoot 116 2 58 115 = true :=
  ⟨MinModulusSeven.Cert116.P5_c0, MinModulusSeven.Cert116.P5_c1, MinModulusSeven.Cert116.P5_c2, MinModulusSeven.Cert116.P5_c3, MinModulusSeven.Cert116.P5_c4, MinModulusSeven.Cert116.P5_c5, MinModulusSeven.Cert116.P5_c6⟩
