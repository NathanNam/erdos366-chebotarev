import SK920End
import SK906End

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


open Finset Sensor WindowPrice
variable {D : Type} [Fintype D] (n : ℕ) (J : D → Band) (g : Factor)
set_option maxHeartbeats 4500000
set_option maxRecDepth 27000

theorem levels926 {M : Type} [AddCommMonoid M] (f : Simplex901 D n → M) :
    (∑ k : Fin (n+1), ∑ z : Shell901 D k.val, f (lift917 k z)) = ∑ x, f x := by
  let F : (Σ k : Fin (n+1), Shell901 D k.val) → Simplex901 D n := fun z => lift917 z.1 z.2
  have h : Function.Bijective F := by
    constructor
    · rintro ⟨k,z⟩ ⟨j,w⟩ e
      have hzw : z.val = w.val := congrArg (fun a : Simplex901 D n => a.val) e
      have hk : k = j := Fin.ext (z.property.symm.trans ((congrArg degree901 hzw).trans w.property))
      subst j
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hzw))
    intro x
    exact ⟨⟨⟨degree901 x.val,Nat.lt_succ_of_le x.property⟩,⟨x.val,rfl⟩⟩,rfl⟩
  have ht := (Equiv.ofBijective F h).sum_comp f
  rw [Fintype.sum_sigma] at ht
  exact ht

def volume926 := ∑ x : Simplex901 D n, (g * scale901 J x.val).val

theorem rates926 (ω κ R : ℝ) :
    (∑ k : Fin (n+1), ∑ z : Shell901 D k.val,
        ((g * scale901 J z.val).val * ω / κ) * R) =
      (volume926 n J g * ω / κ) * R := by
  have he := levels926 n (fun x : Simplex901 D n =>
    ((g * scale901 J x.val).val * ω / κ) * R)
  simp only [lift917] at he
  rw [he,← sum_mul,← sum_div,← sum_mul]
  rfl

theorem final926 (ω t : ℝ) :
    (∑ c : Column911 D n, ω / edge912 J g t c (n+1)) =
      g.val * ((∑ i, ω / (J i).hi) * shellMass901 J n) := by
  rw [Fintype.sum_prod_type]
  simp only [edge912, Nat.not_succ_le_self, ite_false]
  exact last906 n J g (fun _ => ω)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.levels926
#print axioms Erdos366.Skeleton.Neutral.volume926
#print axioms Erdos366.Skeleton.Neutral.rates926
#print axioms Erdos366.Skeleton.Neutral.final926
