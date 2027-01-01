import SK1558End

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
omit [IsGalois ℚ E] in
theorem lift1761 {m : Multiplier E} {A B : Set (Fin (batch G) → 𝓞 E)}
    [Fintype ↥A] [Fintype ↥B] (h : B = Set.range (affineDigit m A)) :
    ∃ u : ↥B → ↥A × (Fin (batch G) → Residue m),
      (∀ F : ↥A → ℝ, (𝔼 z, F (u z).1) = 𝔼 z, F z) ∧
      ∀ z b, z.val b = m.value * (u z).1.val b + boundedDigit m ((u z).2 b) := by
  subst B
  let u := affineEquiv m A
  refine ⟨u.symm,?_,?_⟩
  · intro F
    calc
      _ = 𝔼 p : ↥A × (Fin (batch G) → Residue m), F p.1 :=
        Fintype.expect_equiv u.symm _ _ fun _ => rfl
      _ = _ := by rw [← Finset.univ_product_univ, Finset.expect_product]; simp
  · intro z b
    exact congrFun (congrArg Subtype.val (u.apply_symm_apply z).symm) b

def projection1761 (f₀ f : Frame G δ Unit tag I tr) (i : L)
    (A : ℝ) (U : (E →+* ℂ) → ℝ) : Prop :=
  letI := (fromFrame1505 f).leaf.fin i
  letI := (fromFrame1505 f₀).leaf.fin i
  ∃ u : ↥((fromFrame1505 f).leaf.L i) → ↥((fromFrame1505 f₀).leaf.L i),
    (∀ F : ↥((fromFrame1505 f₀).leaf.L i) → ℝ, (𝔼 z, F (u z)) = 𝔼 z, F z) ∧
    ∀ z b (σ : E →+* ℂ), ∃ w : 𝓞 E, ‖σ w‖ ≤ exp A ∧
      ‖σ (z.val b) - σ w‖ ≤ U σ * ‖σ ((u z).val b)‖

omit [IsGalois ℚ E] in
theorem step1761 {R : List (Entry L E)} {m : L → Multiplier E} {V : ℝ} {p : ℕ}
    (one : 1 ≤ V) (fixed : log (fieldCost E) ≤ V)
    (slot : Slot G V p R m) (i : L)
    {f₀ f g : Frame G δ Unit tag I tr} (add : Added m f g) (j : ℕ)
    {U : (E →+* ℂ) → ℝ} (prev : projection1761 f₀ f i (heightAt V j) U) :
    projection1761 f₀ g i (heightAt V (j+1)) (fun σ => U σ * ‖σ (m i).value‖)
    := by
  obtain ⟨sp,_,gen,logp,v,hv⟩ := slot
  have prime : p.Prime := by rw [← v.property]; exact v.val.resPrime.property
  have : Fact p.Prime := ⟨prime⟩
  have hd : (m i).value ∣ (p:𝓞 E) := by
    apply Ideal.mem_span_singleton.mp
    apply (Erdos366.SplitDigits.kernel sp (hv i) _).mpr
    intro g _
    apply (coord_zero sp v g _).mp
    rw [map_natCast,ZMod.natCast_self]
  have hnext : nextHeight E p (heightAt V j) V ≤ heightAt V (j+1) := by
    have two : log 2 ≤ 1 := by
      have hlog := log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
      linarith only [hlog]
    have digit : log (fieldCost E * p) ≤ V+V := by
      have hp : (0:ℝ) < p := by exact_mod_cast prime.pos
      rw [log_mul (lt_of_lt_of_le zero_lt_one (fieldCost_ge E)).ne' hp.ne']
      exact add_le_add fixed logp
    have hpos : 0 ≤ V*(j:ℝ) := mul_nonneg (zero_le_one.trans one) (Nat.cast_nonneg _)
    unfold nextHeight Erdos366.Paths.heightAt
    rw [Nat.cast_succ,← le_sub_iff_add_le]
    apply max_le
    · linarith only [one,two]
    · linarith only [one,two,digit,hpos]
  cases add with
  | mk ds _ _ ns _ _ ch =>
    let := (ns ()).fin i
    let := (ds ()).fin i
    obtain ⟨u,ue,uz⟩ := lift1761 (ch.2.1 () i)
    obtain ⟨l,le,lp⟩ := prev
    refine ⟨fun z => l (u z).1,fun F => (ue (fun r => F (l r))).trans (le F),?_⟩
    intro z b σ
    obtain ⟨x,hx,hu⟩ := lp (u z).1 b σ
    refine ⟨(m i).value*x+boundedDigit (m i) ((u z).2 b),?_,?_⟩
    · exact (coordinate_bound (m i) prime.pos hd x ((u z).2 b) σ hx (gen i σ)).trans
        (exp_le_exp.mpr hnext)
    · have eb : z.val b = (m i).value * (u z).1.val b + boundedDigit (m i) ((u z).2 b) := uz z b
      rw [eb]
      let φ := σ.comp (algebraMap (𝓞 E) E)
      change ‖φ ((m i).value * (u z).1.val b + _) - φ ((m i).value * x + _)‖ ≤ _
      rw [map_add,map_add,add_sub_add_right_eq_sub,map_mul,map_mul,← mul_sub,norm_mul,
        mul_comm, mul_right_comm (U σ)]
      exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lift1761
#print axioms Erdos366.Skeleton.Neutral.projection1761
#print axioms Erdos366.Skeleton.Neutral.step1761
