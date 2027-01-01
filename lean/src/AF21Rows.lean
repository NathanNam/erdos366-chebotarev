import AF21Sum
import AE21Free

namespace Erdos366.Fibres
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Global366 Global366.Jet Erdos366.Layer
open OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
variable {ι : Type} {r m : ℕ}

open Erdos366.Primary Erdos366.Depth

variable (pos : ι → Fin m) (X : Fin m → Fin r) (D : Fin m → Fin r → 𝓞 E)

def graph (i : ι) := lifted X D (pos i)

omit [NumberField E] [IsGalois ℚ E] in
theorem graph_free (τ : ι → Layer.Slot p E) (ht : Distinct pos τ)
    (hx : Function.Injective X) (ha : ∀ i, Outer X (D i)) :
    Independent τ (fun i j => (graph pos X D i j : E)) := by
  intro t
  let I := {k // τ k = τ t}
  let f : I → Fin m := fun i => pos i.val
  have hf : Function.Injective f :=
    fun i j he => Subtype.ext (ht i.val j.val he (i.property.trans j.property.symm))
  apply LinearIndependent.of_comp (LinearMap.funLeft E E X)
  refine Eq.mp ?_ ((Pi.linearIndependent_single_one (Fin m) E).comp f hf)
  congr 1
  funext i j
  change (Pi.single (pos i.val) (1 : E) : Fin m → E) j = (lifted X D (pos i.val) (X j) : E)
  rw [select_row pos X D hx ha]
  by_cases he : j = pos i.val
  · subst j; simp [unitRows]
  · simp [unitRows,Pi.single_eq_of_ne he]

omit [NumberField E] [IsGalois ℚ E] in
theorem select_value {S : Type} [CommRing S] (φ : 𝓞 E →+* S)
    (hx : Function.Injective X) (ha : ∀ i, Outer X (D i)) (i : ι) (a : Fin m) :
    φ (graph pos X D i (X a)) = if a = pos i then 1 else 0 := by
  rw [graph,select_row pos X D hx ha]
  by_cases he : a = pos i
  · subst a; simp [unitRows]
  · simp [unitRows,he]

omit [NumberField E] [IsGalois ℚ E] in
theorem graph_inputs {S : Type} [CommRing S] (φ : 𝓞 E →+* S)
    (hx : Function.Injective X) (ha : ∀ i, Outer X (D i)) :
    ExactInputs pos (rowMap (fun i j => φ (graph pos X D i j))) := by
  constructor
  · intro i j hij z
    change (∑ k, φ (lifted X D (pos i) k) * z k) = ∑ k, φ (lifted X D (pos j) k) * z k
    rw [hij]
  · intro t
    refine ⟨∑ a, Pi.single (X a) (t a),?_⟩
    intro i
    rw [map_sum,Finset.sum_apply]
    have he (a : Fin m) :
        rowMap (fun i j => φ (graph pos X D i j)) (Pi.single (X a) (t a)) i =
          if a = pos i then t a else 0 := by
      change (∑ j, φ (graph pos X D i j) * (Pi.single (X a) (t a) : Col S r) j) = _
      rw [Finset.sum_eq_single (X a)]
      · rw [select_value pos X D φ hx ha,Pi.single_eq_same]
        split <;> simp
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj,mul_zero]
      · simp
    simp only [he,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end
end Erdos366.Fibres
