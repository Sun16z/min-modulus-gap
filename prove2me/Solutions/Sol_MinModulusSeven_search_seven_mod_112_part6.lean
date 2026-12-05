import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P6_c0 : checkRoot 112 16 17 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P6_c1 : checkRoot 112 28 29 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P6_c2 : checkRoot 112 56 57 111 = true := by decide +kernel

theorem solution :
    checkRoot 112 16 17 111 = true ∧
    checkRoot 112 28 29 111 = true ∧
    checkRoot 112 56 57 111 = true :=
  ⟨MinModulusSeven.Cert112.P6_c0, MinModulusSeven.Cert112.P6_c1, MinModulusSeven.Cert112.P6_c2⟩
