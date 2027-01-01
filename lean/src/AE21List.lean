import AE21Vector

namespace Erdos366.Primary
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Filter NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Prefix
variable {ι : Type} {u : Ultrafilter ι} {S : Series u} {I : Sector}
open Erdos366.Diagonal
variable {E : Type} [Field E] [NumberField E] {m r : ℕ}
    (x : Fin m → Fin r) (a : Fin m → Fin r → 𝓞 E) (n : ℕ)
local notation "T" => (Fin r → ModO E n)

variable [NeZero n] {δ ε : Type} (b : Plane)
  (f : δ → Fin r → 𝓞 E) (w : δ → Plane) (l : List δ)

theorem has_forms (W : World S) (z : W.Val (fun _ => T)) :
    W.Has (forms S I b (dvd_refl n) f w l) z ↔
      W.Has (Probe.tap (I := I) b) z ∧
      ∀ j ∈ l, W.Has (Probe.tap (I := I) (w j)) (fun i ω => rowO E n (f j) (z i ω)) := by
  unfold forms known
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.foldr_cons,World.has_sup,ih,World.has_pull]
    simp only [self_row,List.forall_mem_cons]
    exact ⟨fun h => ⟨h.1.1,h.2.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.1,h.2.1⟩⟩

/-- Both inclusions of the list of weighted matrix rows. Coefficients
are checked at the level of integral representatives. -/
def Lists (M : Matrix (Fin r) (Fin r) (𝓞 E)) (h : Fin r → Plane) (t : Plane)
    (s : List (Fin m)) : Prop :=
  (∀ j, (∃ i ∈ s, M j = axis E x i ∧ h j = t) ∨
        (∃ i ∈ l, M j = f i ∧ h j = w i)) ∧
  (∀ i ∈ s, ∃ j, M j = axis E x i ∧ h j = t) ∧
  (∀ i ∈ l, ∃ j, M j = f i ∧ h j = w i)

theorem vector_iff (M : Matrix (Fin r) (Fin r) (𝓞 E)) (h : Fin r → Plane) (t : Plane)
    (s : List (Fin m)) (hs : Lists x f w l M h t s) (W : World S) (z : W.Val (fun _ => T)) :
    (∀ j, W.Has (Probe.tap (I := I) (h j)) (fun i ω => flagO E n M (z i ω) j)) ↔
    (∀ j ∈ s, W.Has (Probe.tap (I := I) t) (fun i ω => rowO E n (axis E x j) (z i ω))) ∧
    (∀ j ∈ l, W.Has (Probe.tap (I := I) (w j)) (fun i ω => rowO E n (f j) (z i ω))) := by
  change (∀ j, W.Has (Probe.tap (I := I) (h j)) (fun i ω => rowO E n (M j) (z i ω))) ↔ _
  constructor
  · intro H
    constructor
    · intro i hi
      obtain ⟨j,hj,he⟩ := hs.2.1 i hi
      rw [← hj,← he]
      exact H j
    · intro i hi
      obtain ⟨j,hj,he⟩ := hs.2.2 i hi
      rw [← hj,← he]
      exact H j
  · intro H j
    rcases hs.1 j with ⟨i,hi,hj,he⟩|⟨i,hi,hj,he⟩
    · rw [hj,he]; exact H.1 i hi
    · rw [hj,he]; exact H.2 i hi

end
end Erdos366.Primary
