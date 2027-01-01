import AC21Forms

namespace Erdos366.Prefix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Filter OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone
variable {ι : Type} {u : Ultrafilter ι} {S : Series u} {I : Sector}
  {X Y D : Type} [Finite X] [AddCommGroup X] [Finite Y] [AddCommGroup Y]
  [Finite D] [AddCommGroup D]
  (b t : Plane) (f : D →+ X) (r : X →+ Y)
local notation "Obs" => Probe S I
local notation "PX" => Probe S I (fun _ => X)
local notation "PD" => Probe S I (fun _ => D)
local notation "PY" => Probe S I (fun _ => Y)

open NumberField
variable {E : Type} [Field E] [NumberField E] {P d n : ℕ} [NeZero P] [NeZero n] [NeZero d]
  {α : Type} [Fintype α] {δ : Type}

variable {ε : Type}

/-- A first list of full forms (the differences), followed by a second
list read on a divisor (the flags). Take d=n for full flags. -/
def graph (S : Series u) (I : Sector) (b U : Plane) (hd : d ∣ n)
    (a : δ → α → 𝓞 E) (l : List δ) (g : ε → α → 𝓞 E) (w : ε → Plane) (k : List ε) :=
  forms S I b (dvd_refl n) a (fun _ => U) l ⊔ forms S I b hd g w k

variable (U : Plane) (hd : d ∣ n) (a : δ → α → 𝓞 E) (l : List δ)
  (g : ε → α → 𝓞 E) (w : ε → Plane) (k : List ε)
  (hb : ∀ z ∈ I, temp z b ≤ temp z U)
  (hw : ∀ j ∈ k, ∀ z ∈ I, temp z b ≤ temp z (w j))
  (hu : ∀ j ∈ k, ∀ z ∈ I, temp z (w j) ≤ temp z U)

include hb hu in
theorem graph_upper :
    graph S I b U hd a l g w k ≤ Probe.tap U :=
  sup_le (forms_below _ _ _ _ _ _ hb (fun _ _ _ _ => le_rfl))
    (forms_below _ _ _ _ _ _ hb hu)

include hb hw in
theorem graph_pull (P₀ c : ℕ) [NeZero P₀] (hp : P = P₀*c) (hc : Nat.Coprime c d)
    (hd' : P₀*d ∣ P*n) :
    (graph S I b U hd' a l g w k).pull b (fun _ => coord α (embed E P n)) =
      graph S I b U hd a l g w k := by
  unfold graph
  rw [Probe.pull_sup,tuple_forms b P 1 (mul_one P).symm (Nat.coprime_one_left n)
    (dvd_refl n) (dvd_refl (P*n)) a _ l (fun _ _ => hb),
    tuple_forms b P₀ c hp hc hd hd' g w k hw]

end
end Erdos366.Prefix
