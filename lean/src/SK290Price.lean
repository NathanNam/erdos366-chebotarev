import SK290Wire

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


open Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped BigOperators
variable {F B ν μ X : Type} [Field F] [Field B] (Y : Gauss.Trial F ν X)
  (path : ν → Finset μ)

attribute [local instance] Cone.costs
variable [Finite X] [Nonempty X] [Finite ν] [Finite μ]
  {a : Arena F B} {p : PriceAt B} (hg : Good a p)
  (w : ν → ℝ) (u : μ → ℝ)

omit [Nonempty X] [Finite ν] [Finite μ] in
theorem tapeEval290 (R : Rows X) (r : ℝ) (σ : F →+* B) (z : μ → B) :
    MvPolynomial.eval₂Hom σ z ∘ ((recode290 Y path).tape R r).total =
      MvPolynomial.eval₂Hom σ (send290 path z) ∘ (Y.tape R r).total := by
  rw [tape290]
  exact funext fun _ => eval290 path σ z _

include hg in
/-- Exact comparison when both prescribed tori are covered. The inverse
point is only used for evaluating polynomials over the field B. -/
theorem price290 (hf : ∀ i, p.av (send290 path (a.x u) i) = Real.exp (-w i))
    (hr : ∃ z : μ → B, (∀ j, p.av (z j) = Real.exp (-u j)) ∧ send290 path z = a.x w) :
    (recode290 Y path).price a p u = Y.price a p w := by
  obtain ⟨R,hR⟩ := Y.env.rows_exists
  have hd : Dominates a p a p := by
    intro _ _ L T _
    exact le_rfl
  have hstage (r : ℝ) :
      (recode290 Y path).stage a R r p u = Y.stage a R r p w := by
    rw [Trial.stage,Trial.stage,Trial.tape_ord,Trial.tape_ord]
    congr 1
    apply le_antisymm
    · have he := tapeEval290 Y path R r a.emb (a.x u)
      have hn := Gauss.eval_ne (hg.inj u) ((recode290 Y path).tape_ne R r)
      change MvPolynomial.eval₂Hom a.emb (a.x u) ∘ _ ≠ 0 at hn
      rw [he] at hn
      exact (congrArg (p.price.real (Y.tape R r).lay) he).le.trans
        (hd.eval hg _ (Y.tape_int R r) _ w hf hn)
    · obtain ⟨z,hz,he⟩ := hr
      have hm := tapeEval290 Y path R r a.emb z
      rw [he] at hm
      have hn := Gauss.eval_ne (hg.inj w) (Y.tape_ne R r)
      change MvPolynomial.eval₂Hom a.emb (a.x w) ∘ _ ≠ 0 at hn
      rw [← hm] at hn
      exact (congrArg (p.price.real (Y.tape R r).lay) hm.symm).le.trans
        (hd.eval hg _ ((recode290 Y path).tape_int R r) z u hz hn)
  apply tendsto_nhds_unique ((recode290 Y path).tendsto_stage a hR.symm p u)
  exact (Y.tendsto_stage a hR.symm p w).congr (fun r => (hstage r).symm)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tapeEval290
#print axioms Erdos366.Skeleton.Neutral.price290
