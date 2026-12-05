import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P6_c0 : checkRoot 118 2 28 39 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P6_c1 : checkRoot 118 2 40 67 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P6_c2 : checkRoot 118 2 68 117 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P6_c3 : checkRoot 118 59 60 117 = true := by decide +kernel

theorem solution :
    checkRoot 118 2 28 39 = true ∧
    checkRoot 118 2 40 67 = true ∧
    checkRoot 118 2 68 117 = true ∧
    checkRoot 118 59 60 117 = true :=
  ⟨MinModulusSeven.Cert118.P6_c0, MinModulusSeven.Cert118.P6_c1, MinModulusSeven.Cert118.P6_c2, MinModulusSeven.Cert118.P6_c3⟩
