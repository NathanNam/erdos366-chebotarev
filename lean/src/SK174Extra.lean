import SK174ExtraRange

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

set_option maxHeartbeats 440000
section
variable {C D : Type} [Fintype C] [Fintype D]
variable (r : Readings E C G)

/-- All unprimed outputs, before multiplying by either matrix. -/
def extraVector (z : r.Ω) (i : Fin r.A × Fin (batch G) × C) : 𝓞 E :=
  r.value i.1 i.2.1 i.2.2 z

omit [IsGalois ℚ E] in
theorem extraSupply {v : FinPlace E} (Z : ScaledModel v 0)
    (a : Fin r.A) (b : Fin (batch G)) (m : C → 𝓞 E) {H t : ℝ} (ht : t ≤ H) :
    (WindowPrice.Test.tap (literal r a b m) t).read Z ≤
      Read.tap (up H) (fun _ => extraVector r) := by
  rw [WindowPrice.Test.read_tap]
  refine ((WindowPrice.Tap.read_mono Z _ ht).trans
    (WindowPrice.Tap.read_le_tap Z _ _)).trans (Read.le_iff.mpr ?_)
  intro W y hy
  rw [World.sees_tap] at hy
  let f (z : Fin r.A × Fin (batch G) × C → 𝓞 E) : 𝓞 E :=
    ∑ i, ∑ c, r.mix a i * (m c * z (i,b,c))
  exact World.sees_tap.mpr ⟨hy.1, hy.2.map (fun _ => f)⟩

omit [IsGalois ℚ E] in
/-- A single vector reading supplies both families for every choice of
the two integral matrices. Price that reading by its actual range. -/
theorem extraVectorCost (sys : WindowPrice.System E)
    (M : Matrix D C (𝓞 E)) (h : D → ℝ) {H : ℝ} (hn : 0 ≤ H)
    (hf : ∀ i, r.floor i ≤ H) (hh : ∀ i k, r.floor i + h k ≤ H) :
    sys.C.cost (ground r + extension r M h) ≤
      r.out.mass * H * Real.log (Set.range (extraVector r)).ncard := by
  have hw : r.env.Typed r.out (extraVector r) := by
    intro u v hv
    exact funext fun i => r.typed i.1 i.2.1 i.2.2 hv
  rw [← zero_add (_ * Real.log _), ← sys.C_transfer.cost_zero (A := r.env)]
  apply sys.C_transfer.cost_le_of_ub
  intro Z
  have h0 := Read.tap_ub (L := Z.series) (A := fun _ => r.env)
    (f := fun _ => extraVector r)  (up H) 0 (.of_forall fun _ => hw)
  simp only [temp_up, temp_zero, sub_zero, max_eq_left hn, Sector.width_const, Asymptotic.mk_const,
    Read.tap_zero] at h0
  refine h0.mono ?_ bot_le
  simp only [ground, extension, WindowPrice.Test.read_add, WindowPrice.Test.read_sum]
  apply sup_le
  · exact Finset.sup_le fun a _ => Finset.sup_le fun b _ => Finset.sup_le fun c _ =>
      extraSupply r Z a b (fun j => if c = j then 1 else 0) (hf a)
  · exact Finset.sup_le fun a _ => Finset.sup_le fun b _ => Finset.sup_le fun i _ =>
      extraSupply r Z a b (M i) (hh a i)
end
omit [IsGalois ℚ E] in
/-- Spectral 13161–13170. The unprimed output vector supplies all basal
and incremental readings. Only the house of those outputs is needed. -/
theorem extraCost {C D : Type} [Fintype C] [Fintype D]
    (a : Plan d G) (j : C → Alphabet d) (sys : WindowPrice.System E)
    (M : Matrix D C (𝓞 E)) (h : D → ℝ) (B : ℝ) (hb : 0 < B) (hg : 1 ≤ G)
    (ht : heights d a B) (hf : ∀ i, a.floor i ≤ 2*(G:ℝ)^6)
    (hh : ∀ i k, a.floor i + h k ≤ 2*(G:ℝ)^6) :
    let r := restrictTo d a j
    sys.C.cost (ground r + extension r M h) / normalizer r ≤
      (2 * Fintype.card C * (Module.finrank ℚ E : ℝ) * (B + 3)) * (G:ℝ)^106 := by
  let r := restrictTo d a j
  have hn : 0 < normalizer r :=
    mul_pos (mul_pos (Nat.cast_pos.mpr r.many) (batch_pos G)) r.out.mass_pos
  have hr := extraRange (extraVector r) (by positivity : 0 ≤ B * (G:ℝ)^100)
    (fun z i σ => (ht i.1 (j i.2.2) (z (i.1, i.2.2)) i.2.1 σ).1)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_mul] at hr
  have hw : B * (G:ℝ)^100 + 3 ≤ (B + 3) * (G:ℝ)^100 := by
    have h1 : (1 : ℝ) ≤ G := by exact_mod_cast hg
    linarith only [one_le_pow₀ (n := 100) h1]
  have hu := hr.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  have hm : 0 < r.out.mass := r.out.mass_pos
  refine (div_le_iff₀ hn).mpr ((extraVectorCost r sys M h
    (by positivity : 0 ≤ 2*(G:ℝ)^6) hf hh).trans ?_)
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_
  unfold normalizer
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.extraVector
#print axioms Erdos366.Skeleton.Neutral.extraSupply
#print axioms Erdos366.Skeleton.Neutral.extraVectorCost
#print axioms Erdos366.Skeleton.Neutral.extraCost
