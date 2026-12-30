import SCullenRepunits

/-!
# Formal audit of `SCullenRepunits` (`arXiv:2009.04052`)

Verifies exact statement conformance against pure-Mathlib `SCullenRepunits.Statement` and checks
that every exported theorem depends strictly on Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

example : SCullenRepunits.LengthThreeTuplesFiniteStatement :=
  SCullenRepunits.s_cullen_repunit_len3_finite

example : SCullenRepunits.LengthGeFourTuplesFiniteStatement :=
  SCullenRepunits.s_cullen_repunit_len_ge4_finite

example : SCullenRepunits.MainTuplesFiniteStatement :=
  SCullenRepunits.s_cullen_repunit_tuples_finite

example : SCullenRepunits.MainValuesFiniteStatement :=
  SCullenRepunits.s_cullen_repunits_finite

example : SCullenRepunits.FixedSCorollaryStatement :=
  SCullenRepunits.s_cullen_repunit_fixed_s_finite

example : SCullenRepunits.InfiniteFamilyN1Statement :=
  SCullenRepunits.s_cullen_infinite_family_n1

example : SCullenRepunits.InfiniteFamilyN2Len3Statement :=
  SCullenRepunits.s_cullen_infinite_family_n2_len3

/--
info: 'SCullenRepunits.s_cullen_repunit_len3_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SCullenRepunits.s_cullen_repunit_len3_finite

/--
info: 'SCullenRepunits.s_cullen_repunit_len_ge4_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SCullenRepunits.s_cullen_repunit_len_ge4_finite

/--
info: 'SCullenRepunits.s_cullen_repunit_tuples_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SCullenRepunits.s_cullen_repunit_tuples_finite

/--
info: 'SCullenRepunits.s_cullen_repunits_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SCullenRepunits.s_cullen_repunits_finite

/--
info: 'SCullenRepunits.s_cullen_repunit_fixed_s_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SCullenRepunits.s_cullen_repunit_fixed_s_finite

/--
info: 'SCullenRepunits.s_cullen_infinite_family_n1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SCullenRepunits.s_cullen_infinite_family_n1

/--
info: 'SCullenRepunits.s_cullen_infinite_family_n2_len3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SCullenRepunits.s_cullen_infinite_family_n2_len3
