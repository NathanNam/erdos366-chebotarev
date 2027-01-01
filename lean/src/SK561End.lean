import SK545End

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


open Finset
open scoped BigOperators
variable {V ν X F : Type} [Field F] [Fintype V] {Λ : V → Type}
set_option maxHeartbeats 1600000

def product561 (χ : ∀ v, Λ v → ν → F) (z : ∀ v, Λ v) (l : ν) :=
  ∏ v, χ v (z v) l

theorem legal561 (χ : ∀ v, Λ v → ν → F) (hχ : ∀ v j, phases209 (χ v j))
    (z : ∀ v, Λ v) : phases209 (product561 χ z) := by
  intro l
  suffices aux : ∀ s : Finset V, ∃ n : ℕ, 0 < n ∧ (∏ v ∈ s, χ v (z v) l)^n = 1 from aux univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨n,hn,en⟩ := ih
    obtain ⟨m,hm,em⟩ := hχ i (z i) l
    refine ⟨m*n, Nat.mul_pos hm hn, ?_⟩
    rw [prod_insert hi,mul_pow,pow_mul,em,one_pow,one_mul,Nat.mul_comm m n,pow_mul,en,one_pow]

theorem peel561 (χ : ∀ v, Λ v → ν → F) (v : V) (z : ∀ w, Λ w) (o : Option ν) :
    lift209 (product561 χ z) o = lift209 (χ v (z v)) o *
      lift209 (product561 (Λ:=fun w : {w // w ≠ v} => Λ w.val)
        (fun w => χ w.val) (fun w => z w.val)) o := by
  cases o with
  | none => exact (one_mul (1:F)).symm
  | some l =>
    have e := Fintype.prod_subtype_mul_prod_subtype (fun w => w = v) (fun w => χ w (z w) l)
    let _ : Fintype {w // w = v} := Subtype.fintype (fun w => w = v)
    exact e.symm.trans (congrArg₂ (· * ·)
      (Fintype.prod_subsingleton (fun w : {w // w = v} => χ w.val (z w.val) l) ⟨v,rfl⟩) rfl)

variable [∀ v, Fintype (Λ v)] [∀ v, Nonempty (Λ v)] [Fintype X]

theorem average561 (v : V)
    (g : (∀ w : {w // w ≠ v}, Λ w.val) → Λ v → X → ℝ) {A : ℝ}
    (hg : ∀ u, (𝔼 j, 𝔼 x, g u j x) ≤ A) :
    (𝔼 z : (∀ w, Λ w), 𝔼 x, g (fun w => z w.val) (z v) x) ≤ A := by
  let e := Equiv.piSplitAt v Λ
  let f := fun p : Λ v × (∀ w : {w // w ≠ v}, Λ w.val) => 𝔼 x, g p.2 p.1 x
  have he : (𝔼 z : (∀ w, Λ w), 𝔼 x, g (fun w => z w.val) (z v) x) = 𝔼 p, f p :=
    Fintype.expect_equiv e _ f (fun _ => rfl)
  have eq : (𝔼 p, f p) = 𝔼 j, 𝔼 u, 𝔼 x, g u j x := expect_product univ univ f
  rw [he,eq,expect_comm]
  exact (expect_le_expect (s:=univ) (g:=fun _ => A) fun u _ => hg u).trans_eq
    (Fintype.expect_const A)

theorem shells561 (χ : ∀ v, Λ v → ν → F) (hχ : ∀ v j, phases209 (χ v j))
    (v : V) (τ : F →+* ℂ) (R : Option ν → ℝ) (cost : (Option ν → ℂ) → X → ℝ) (A : ℝ)
    (h : ∀ t : Option ν → ℂ, (∀ o, ‖t o‖ = R o) →
      ∃ g : Λ v → X → ℝ, (∀ j x, 0 ≤ g j x) ∧ (𝔼 j, 𝔼 x, g j x) ≤ A ∧
        ∀ j x, cost (fun o => τ (lift209 (χ v j) o) * t o) x ≤ Real.exp (2*g j x))
    (t : Option ν → ℂ) (ht : ∀ o, ‖t o‖ = R o) :
    ∃ g : (∀ w, Λ w) → X → ℝ, (∀ j x, 0 ≤ g j x) ∧ (𝔼 j, 𝔼 x, g j x) ≤ A ∧
      ∀ j x, cost (fun o => τ (lift209 (product561 χ j) o) * t o) x ≤ Real.exp (2*g j x) := by
  let L := fun w : {w // w ≠ v} => Λ w.val
  let r := product561 (Λ:=L) (fun w => χ w.val)
  let u := fun (p : ∀ w, L w) o => τ (lift209 (r p) o) * t o
  have hu (p : ∀ w, L w) (o) : ‖u p o‖ = R o := by
    have hp : phases209 (r p) := legal561 (Λ:=L) (fun w => χ w.val) (fun w => hχ w.val) p
    obtain ⟨n,hn,he⟩ := phasesLift209 hp o
    have e : ‖τ (lift209 (r p) o)‖ = 1 := by
      apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp
      rw [← norm_pow,← map_pow,he,map_one,norm_one]
    exact (norm_mul _ _).trans (by rw [e,one_mul,ht])
  choose g h₀ hg hm using fun p => h (u p) (hu p)
  refine ⟨fun z => g (fun w => z w.val) (z v),fun _ => h₀ _ _,average561 v g hg,?_⟩
  intro z x
  simp only [peel561 χ v z,map_mul,mul_assoc]
  exact hm (fun w => z w.val) (z v) x


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.product561
#print axioms Erdos366.Skeleton.Neutral.legal561
#print axioms Erdos366.Skeleton.Neutral.peel561
#print axioms Erdos366.Skeleton.Neutral.average561
#print axioms Erdos366.Skeleton.Neutral.shells561
