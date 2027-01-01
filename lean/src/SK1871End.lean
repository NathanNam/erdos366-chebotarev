import SK1860End
import SK1761Step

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
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.QuotientTerm Erdos366.RegisterGate Erdos366.Paths Erdos366.DigitLifts
open Erdos366.RunFactors (Added Frame Slot)
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate
open scoped BigOperators NumberField
open Real
set_option maxHeartbeats 9400000
set_option maxRecDepth 18000

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tr : Tree L Unit}
open scoped NNRat
omit [IsGalois ℚ E]


theorem lift1871 {m : Section1817 E} {A B : Set (Fin (batch G) → 𝓞 E)}
    [Fintype ↥A] [Fintype ↥B] (h : B = Set.range (combine1817 m A))
    (inj : Function.Injective (combine1817 m A)) :
    ∃ u : ↥B → ↥A × (Fin (batch G) → m.A),
      (∀ F : ↥A → ℝ, (𝔼 z, F (u z).1) = 𝔼 z, F z) ∧
      ∀ z b, z.val b = m.value * (u z).1.val b + m.lift ((u z).2 b) := by
  subst B
  let u := Equiv.ofInjective (combine1817 m A) inj
  refine ⟨u.symm,?_,?_⟩
  · intro F
    calc
      _ = 𝔼 p : ↥A × (Fin (batch G) → m.A), F p.1 :=
        Fintype.expect_equiv u.symm _ _ fun _ => rfl
      _ = _ := by rw [← Finset.univ_product_univ, Finset.expect_product]; simp
  · intro z b
    exact congrFun (congrArg Subtype.val (u.apply_symm_apply z).symm) b

theorem delta1871 {m : L → Section1817 E} (i : L)
    {f g : Frame G δ Unit tag I tr} {p : ℕ} {R : List (Entry L E)}
    (slot : At1845 p R m f) (add : Added1837 m f g) :
    bits1547 g i = bits1547 f i + log (Fintype.card ((m i).A)) := by
  obtain ⟨v,rfl,sp,_,gen,clear⟩ := slot
  cases add with
  | mk ds _ _ ns _ _ ch =>
    change Real.log (Nat.card ↥((ns ()).L i)) / (batch G:ℝ) =
      Real.log (Nat.card ↥((ds ()).L i)) / (batch G:ℝ) + _
    let A := (ds ()).L i
    let : Fintype ↥A := (ds ()).fin i
    let : Nonempty ↥A := (ds ()).ne i
    have ha : (Nat.card ↥A:ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
    have hb : (Fintype.card ((m i).A):ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    have inj := inject1817 sp (over v) _ (m i) (gen i) A (clear sp () i)
    have card : Nat.card ↥((ns ()).L i) =
        Nat.card ↥A * (Fintype.card ((m i).A))^(batch G) := by
      rw [ch.2.1 () i,← Nat.card_congr (Equiv.ofInjective (combine1817 (m i) A) inj),Nat.card_eq_fintype_card,
        Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.card_eq_fintype_card]
    rw [card,Nat.cast_mul,Nat.cast_pow,Real.log_mul ha (pow_ne_zero _ hb),
      Real.log_pow,add_div,mul_div_cancel_left₀ _ (batch_pos G).ne']

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lift1871
#print axioms Erdos366.Skeleton.Neutral.delta1871
