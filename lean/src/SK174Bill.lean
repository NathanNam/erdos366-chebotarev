import SK172End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

open WindowPrice
variable {C : Type} [Fintype C]

omit [IsGalois ℚ E] in
/-- Project one unscaled coordinate to the common product. Neither the
map on letters nor the input assignments need to be independent. -/
private theorem windowPort89 (a : Plan d G) (j : C → Alphabet d)
    {v : FinPlace E} (Z : ScaledModel v 0) (α : Fin a.A) (c : C) :
    ((project d a j α c
      (windows d a α (j c) ((G:ℝ)^300) a.κ₀ a.pos (now d a (j c)) +
        windows d a α (j c) ((G:ℝ)^300) 1 one_pos (a.old α))).read Z).UB ⊥
      (Asymptotic.const Z.U ((markerList d a ((G:ℝ)^300) a.κ₀ a.pos (now d a (j c)) +
        markerList d a ((G:ℝ)^300) 1 one_pos (a.old α)) * batch G)) := by
  have hT : 0 ≤ (G:ℝ)^300 := by positivity
  have h := (wholeWindows d a α (j c) _ _ a.pos (now d a (j c)) hT Z).sup
    (wholeWindows d a α (j c) _ _ one_pos (a.old α) hT Z)
  rw [← Test.read_add, sup_bot_eq, ← map_add, ← Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_comm (batch G:ℝ)] at h
  let f : Assign d a j → (a.pkt α (j c)).Ω := fun w => w (α,c)
  have hm : ∀ᶠ _ in (Z.U : Filter Z.ι),
      (context d a j).Local (a.pkt α (j c)).env f := .of_forall fun _ _ _ _ he => he (α,c)
  have hp := Read.UB.comap (A := fun _ => (a.pkt α (j c)).env)
    (B := fun _ => context d a j) (f := fun _ => f) hm h
  rw [Read.comap_bot hm] at hp
  unfold project
  erw [Test.read_pull]
  exact hp

omit [IsGalois ℚ E] in
private theorem sumPrice89 {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {J : Type} [Fintype J] (sys : WindowPrice.System E)
    (t : J → C → Test E A) (u : J → C → ℝ)
    (hu : ∀ (Z : ScaledModel sys.v₀ 0) i c,
      ((t i c).read Z).UB ⊥ (Asymptotic.const Z.U (u i c))) :
    sys.C.cost (∑ i, ∑ c, t i c) ≤ ∑ i, ∑ c, u i c := by
  have h : sys.C.cost (∑ i, ∑ c, t i c) ≤ sys.C.cost (0 : Test E A) +
      ∑ i, ∑ c, u i c := by
    apply sys.C_transfer.cost_le_of_ub
    intro Z
    simp only [Test.read_sum, Test.read_zero, map_sum]
    exact chargeSum Z fun i => chargeSum Z (hu Z i)
  rw [sys.C_transfer.cost_zero, zero_add] at h
  exact h

omit [IsGalois ℚ E] in
theorem markerCost89 (a : Plan d G) (j : C → Alphabet d) (sys : WindowPrice.System E)
    (pr : Finset Nat.Primes) (l : ℕ) :
    sys.C.cost (restrictTo d a j).markers / normalizer (restrictTo d a j) ≤
      reducedCapacity d a j pr l ((G:ℝ)^300) 0 := by
  have hn : 0 < normalizer (restrictTo d a j) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr a.many) (batch_pos G)) a.out.mass_pos
  simp only [reducedCapacity, mul_zero, add_zero]
  rw [div_le_div_iff_of_pos_right hn]
  let f := fun α c => markerList d a ((G:ℝ)^300) a.κ₀ a.pos (now d a (j c)) +
    markerList d a ((G:ℝ)^300) 1 one_pos (a.old α)
  let r := restrictTo d a j
  let t : Fin a.A → C → Test E r.env := fun α c => project d a j α c
    (windows d a α (j c) ((G:ℝ)^300) a.κ₀ a.pos (now d a (j c)) +
     windows d a α (j c) ((G:ℝ)^300) 1 one_pos (a.old α))
  have h := sumPrice89 sys t (fun α c => f α c * batch G)
    (fun Z α c => windowPort89 d a j Z α c)
  simp only [← Finset.sum_mul] at h
  exact h

omit [IsGalois ℚ E] in
private theorem prefixPort89 {v : FinPlace E} (Z : ScaledModel v 0) (I : Sector)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} (w : X → 𝓞 E) (hw : A.Typed I w)
    (m : ℕ) [NeZero m] (T : ℝ) (ht : 0 ≤ T) :
    ((Test.tap ⟨.full I, w, hw, m⟩ T).read Z).UB ⊥
      (Asymptotic.const Z.U (I.mass * (Module.finrank ℚ E : ℝ) * Real.log m * T)) := by
  have h : ∀ᶠ _ in (Z.U : Filter Z.ι), A.Typed I (fun x => modO m (w x)) :=
    .of_forall fun _ => hw.post (modO m)
  have hu := Probe.read_ub_bot (A := fun _ => A) h (singlePort Z I (dvd_refl m) T)
  have hp : Probe.tap (up 0) ≤ singlePort Z I (dvd_refl m) T := Probe.tap_le_pull _ _ _
  rw [← up_zero, Probe.defect_tap_right hp, singlePort_cap Z I _ ht,
    singlePort_read Z I _ T w hw] at hu
  exact hu

omit [IsGalois ℚ E] in
theorem prefixCost89 (a : Plan d G) (j : C → Alphabet d) (sys : WindowPrice.System E)
    (pr : Finset Nat.Primes) (l : ℕ) :
    sys.C.cost (prefixes (restrictTo d a j) pr l) / normalizer (restrictTo d a j) ≤
      reducedCapacity d a j pr l 0 ((G:ℝ)^250) := by
  have hn : 0 < normalizer (restrictTo d a j) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr a.many) (batch_pos G)) a.out.mass_pos
  let : NeZero (modulus pr l) := ⟨(modulusPositive _ _).ne'⟩
  let r := restrictTo d a j
  let u : ℝ := a.out.mass * (Module.finrank ℚ E : ℝ) * Real.log (modulus pr l) * (G:ℝ)^250
  simp only [reducedCapacity,mul_zero,Finset.sum_const_zero,zero_add]
  rw [div_le_div_iff_of_pos_right hn]
  have h : sys.C.cost (prefixes r pr l) ≤ sys.C.cost (0 : Test E r.env) +
      ∑ _α : Fin a.A, ∑ _k : Fin (batch G), ∑ _c : C, u := by
    apply sys.C_transfer.cost_le_of_ub
    intro Z
    simp only [prefixes,Test.read_sum,Test.read_zero,map_sum]
    refine chargeSum Z fun α => chargeSum Z fun k => chargeSum Z fun c => ?_
    exact prefixPort89 Z r.out (r.value α k c) (r.typed α k c) (modulus pr l)
      ((G:ℝ)^250) (by positivity)
  rw [sys.C_transfer.cost_zero,zero_add] at h
  refine le_trans h (le_of_eq ?_)
  simp only [u,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.markerCost89
#print axioms Erdos366.Skeleton.Neutral.prefixCost89
