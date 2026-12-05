import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P3_c0 : checkRoot 104 2 14 25 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P3_c1 : checkRoot 104 2 26 51 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P3_c2 : checkRoot 104 2 52 103 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P3_c3 : checkRoot 104 4 5 103 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P3_c4 : checkRoot 104 8 9 103 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P3_c5 : checkRoot 104 13 14 103 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P3_c6 : checkRoot 104 26 27 103 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P3_c7 : checkRoot 104 52 53 103 = true := by decide +kernel

theorem solution :
    checkRoot 104 2 14 25 = true ∧
    checkRoot 104 2 26 51 = true ∧
    checkRoot 104 2 52 103 = true ∧
    checkRoot 104 4 5 103 = true ∧
    checkRoot 104 8 9 103 = true ∧
    checkRoot 104 13 14 103 = true ∧
    checkRoot 104 26 27 103 = true ∧
    checkRoot 104 52 53 103 = true :=
  ⟨MinModulusSeven.Cert104.P3_c0, MinModulusSeven.Cert104.P3_c1, MinModulusSeven.Cert104.P3_c2, MinModulusSeven.Cert104.P3_c3, MinModulusSeven.Cert104.P3_c4, MinModulusSeven.Cert104.P3_c5, MinModulusSeven.Cert104.P3_c6, MinModulusSeven.Cert104.P3_c7⟩
