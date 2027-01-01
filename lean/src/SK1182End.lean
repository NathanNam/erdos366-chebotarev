import SK1181End
import SK1178End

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


open Finset WindowPrice
open scoped BigOperators
attribute [local instance] Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxRecDepth 65000
set_option maxHeartbeats 6500000

theorem equal1182 {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X]
    (p : X → Y) (h : ∀ q : Y → ℝ, (𝔼 z, q (p z)) = 𝔼 x, q x) (a b : Y) :
    Fintype.card {x // p x = a} = Fintype.card {x // p x = b} := by
  have get (y : Y) : (Fintype.card {x // p x = y} : ℝ) / Fintype.card X =
      1 / (Fintype.card Y : ℝ) := by
    have he := h (fun z => if z = y then 1 else 0)
    simp only [Fintype.expect_eq_sum_div_card,Finset.sum_ite_eq',mem_univ,ite_true] at he
    simpa only [Fintype.card_subtype,Finset.sum_boole] using he
  have hX : (Fintype.card X : ℝ) ≠ 0 := by positivity
  have heq := (div_left_inj' hX).mp ((get a).trans (get b).symm)
  exact_mod_cast heq

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {Ts : ι → Test1162 K} {a : ℝ} (pp : ∀ i, Page1181 (Ts i) a)

abbrev extras1182 (i : ι) :=
  {x // (pp i).pr x = (pp i).pr (Classical.arbitrary (pp i).X)}

omit [Fintype ι] in
theorem split1182 :
    ∃ e : (∀ i, (pp i).X) ≃ (∀ i, (Ts i).X) × (∀ i, extras1182 pp i),
      ∀ x i, (e x).1 i = (pp i).pr (x i) := by
  let q (i : ι) (y : (Ts i).X) : {x // (pp i).pr x = y} ≃ extras1182 pp i :=
    Fintype.equivOfCardEq (equal1182 (pp i).pr (pp i).uniform y _)
  let s (i : ι) : (pp i).X ≃ (Ts i).X × extras1182 pp i :=
    (Equiv.sigmaFiberEquiv (pp i).pr).symm.trans (Equiv.sigmaEquivProdOfEquiv (q i))
  let e : (∀ i, (pp i).X) ≃ (∀ i, (Ts i).X) × (∀ i, extras1182 pp i) :=
    { toFun := fun x => (fun i => (s i (x i)).1, fun i => (s i (x i)).2)
      invFun := fun x i => (s i).symm (x.1 i, x.2 i)
      left_inv := by intro x; funext i; exact (s i).symm_apply_apply (x i)
      right_inv := by
        intro x
        apply Prod.ext <;> funext i
        · exact congrArg Prod.fst ((s i).apply_symm_apply (x.1 i,x.2 i))
        · exact congrArg Prod.snd ((s i).apply_symm_apply (x.1 i,x.2 i)) }
  exact ⟨e,fun _ _ => rfl⟩

theorem uniform1182 (q : (∀ i, (Ts i).X) → ℝ) :
    (𝔼 z : ∀ i, (pp i).X, q (fun i => (pp i).pr (z i))) = 𝔼 x, q x := by
  obtain ⟨e,he⟩ := split1182 pp
  have : ∀ i, Nonempty (extras1182 pp i) :=
    fun i => ⟨⟨Classical.arbitrary (pp i).X,rfl⟩⟩
  refine (Fintype.expect_equiv e _ (fun y => q y.1) (fun x => congrArg q
    (funext fun i => (he x i).symm))).trans ?_
  rw [← univ_product_univ,expect_product]
  simp only [Fintype.expect_const]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.equal1182
#print axioms Erdos366.Skeleton.Neutral.extras1182
#print axioms Erdos366.Skeleton.Neutral.split1182
#print axioms Erdos366.Skeleton.Neutral.uniform1182
