import BQ78Card

namespace Erdos366.BatchGate
open NumberField OAI.NumberTheory.Transcendence.Arith Erdos366.RingGate
open Erdos366.AgreeGate Erdos366.CollisionGate
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {E : Type} [Field E] [NumberField E]

variable {H b r p : ℕ} [Fact p.Prime]

theorem full_read (s : Finset (FinPlace E)) (hb : 0 < b) (hr : r ≤ b)
    (δ : 𝓞 E) (h : ∀ v ∈ s, OneStep v δ) (hH : 0 < H)
    (cover : Covers s H) (over : AboveAll s p) (split : Split E p)
    {I : Type} (size : Nat.card I = total E H p b r)
    (f : I → Fin b → 𝓞 E) (rectangle : Function.Surjective (fun i => observe hr H p (f i))) :
    Function.Bijective (fun i =>
      reduction (actual s hb δ h) (lengths s H p b r) (vector b δ (f i))) := by
  have hp := (Fact.out : p.Prime)
  have : Finite I := Nat.finite_of_card_ne_zero (size.symm ▸
    (Nat.mul_pos (pow_pos hH _) (pow_pos hp.pos _)).ne')
  have tr := digit_transfer hb hr H p s δ h (fun v => power H v.val)
    (fun v => Nat.ordProj_dvd H v.val.resPrime.val) f rectangle
  exact tr.2 (size.trans (digit_card s hb δ h hH cover hp over split r).symm)

def evaluate {O V : Type} [CommRing O] (A : Sites O V b)
    (n : V → ℕ) (M : Matrix (Fin b) (Fin b) O) (x : Fin b → O) :=
  reduction A n (vector b A.delta (M.mulVec x))

theorem range_bijective {I U W : Type} {u : I → U} {f : U → W}
    (q : Function.Bijective (fun i => f (u i))) :
    Function.Bijective (fun x : Set.range u => f x.val) := by
  constructor
  · rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩ h
    exact Subtype.ext (congrArg u (q.1 h))
  · intro w
    obtain ⟨i,hi⟩ := q.2 w
    exact ⟨⟨u i,i,rfl⟩,hi⟩

theorem to_labels {O V β : Type} [CommRing O] (A : Sites O V b)
    (M : β → Matrix (Fin b) (Fin b) O) (L : β → Set (Fin b → O)) (d : β → V → ℕ)
    (q : ∀ i, Function.Bijective (fun x : L i => evaluate A (d i) (M i) x.val)) :
    Labels A M L d := by
  intro i
  have eq : digitsAt A M L d i = fun x : L i => evaluate A (d i) (M i) x.val :=
    funext (local_eq_global A M L i)
  rw [eq]
  exact q i

end
end Erdos366.BatchGate
