import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P6_c0 : checkRoot 116 4 5 115 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P6_c1 : checkRoot 116 29 30 115 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert116.P6_c2 : checkRoot 116 58 59 115 = true := by decide +kernel

theorem solution :
    checkRoot 116 4 5 115 = true ∧
    checkRoot 116 29 30 115 = true ∧
    checkRoot 116 58 59 115 = true :=
  ⟨MinModulusSeven.Cert116.P6_c0, MinModulusSeven.Cert116.P6_c1, MinModulusSeven.Cert116.P6_c2⟩
