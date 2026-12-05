import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert98.P2_c0 : checkUnitRange 98 41 25 96 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert98.P2_c1 : checkRoot 98 2 3 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert98.P2_c2 : checkRoot 98 2 22 97 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert98.P2_c3 : checkRoot 98 7 8 97 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert98.P2_c4 : checkRoot 98 14 15 97 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert98.P2_c5 : checkRoot 98 49 50 97 = true := by decide +kernel

theorem solution :
    checkUnitRange 98 41 25 96 = true ∧
    checkRoot 98 2 3 21 = true ∧
    checkRoot 98 2 22 97 = true ∧
    checkRoot 98 7 8 97 = true ∧
    checkRoot 98 14 15 97 = true ∧
    checkRoot 98 49 50 97 = true :=
  ⟨MinModulusSeven.Cert98.P2_c0, MinModulusSeven.Cert98.P2_c1, MinModulusSeven.Cert98.P2_c2, MinModulusSeven.Cert98.P2_c3, MinModulusSeven.Cert98.P2_c4, MinModulusSeven.Cert98.P2_c5⟩
