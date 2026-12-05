import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P4_c0 : checkRoot 102 2 32 101 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P4_c1 : checkRoot 102 3 4 101 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P4_c2 : checkRoot 102 6 7 101 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P4_c3 : checkRoot 102 17 18 101 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P4_c4 : checkRoot 102 34 35 101 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P4_c5 : checkRoot 102 51 52 101 = true := by decide +kernel

theorem solution :
    checkRoot 102 2 32 101 = true ∧
    checkRoot 102 3 4 101 = true ∧
    checkRoot 102 6 7 101 = true ∧
    checkRoot 102 17 18 101 = true ∧
    checkRoot 102 34 35 101 = true ∧
    checkRoot 102 51 52 101 = true :=
  ⟨MinModulusSeven.Cert102.P4_c0, MinModulusSeven.Cert102.P4_c1, MinModulusSeven.Cert102.P4_c2, MinModulusSeven.Cert102.P4_c3, MinModulusSeven.Cert102.P4_c4, MinModulusSeven.Cert102.P4_c5⟩
