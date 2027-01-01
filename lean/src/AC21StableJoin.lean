import AC21Stable

namespace Erdos366.Prefix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Filter OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Diagonal Erdos366.Scalar OAI.NumberTheory.Beal.Cone

variable {ι : Type} {u : Ultrafilter ι} {S : Series u} {I : Sector}
  {X Y : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
  [∀ i, Finite (Y i)] [∀ i, CommRing (Y i)]

/-- The pull may be a coordinate, an integral row, or any additive map. -/
theorem stable_pull {b : Plane} {P : ℕ} {J : Probe S I Y} (f : ∀ i, X i →+ Y i)
    (h : J.pull b (times Y P) ≤ J) :
    (J.pull b f).pull b (times X P) ≤ J.pull b f := by
  rw [times_natural]
  exact Probe.pull_mono _ h

theorem unit_pull {b : Plane} {P : ℕ} {J : Probe S I Y} (f : ∀ i, X i →+ Y i)
    (h : J.pull b (times Y P) = J) :
    (J.pull b f).pull b (times X P) = J.pull b f := by
  rw [times_natural,h]

variable {δ : Type} (b : Plane) (P : ℕ) (J : δ → Probe S I Y)
    (f : δ → ∀ i, X i →+ Y i) (rows : List δ)

/-- A tuple join at a common floor inherits the upper order of each scalar jet.
Only the entries on the given list are needed. -/
theorem stable_join (h : ∀ a ∈ rows, (J a).pull b (times Y P) ≤ J a) :
    (rows.foldr (fun a R => R ⊔ (J a).pull b (f a)) (Probe.tap b)).pull b (times X P) ≤
      rows.foldr (fun a R => R ⊔ (J a).pull b (f a)) (Probe.tap b) := by
  induction rows with
  | nil => rw [List.foldr_nil,Probe.pull_tap]
  | cons a rows ih =>
    rw [List.foldr_cons,Probe.pull_sup]
    exact sup_le_sup (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))
      (stable_pull _ (h a List.mem_cons_self))

theorem unit_join (h : ∀ a ∈ rows, (J a).pull b (times Y P) = J a) :
    (rows.foldr (fun a R => R ⊔ (J a).pull b (f a)) (Probe.tap b)).pull b (times X P) =
      rows.foldr (fun a R => R ⊔ (J a).pull b (f a)) (Probe.tap b) := by
  induction rows with
  | nil => rw [List.foldr_nil,Probe.pull_tap]
  | cons a rows ih =>
    rw [List.foldr_cons,Probe.pull_sup,ih (fun j hj => h j (List.mem_cons_of_mem _ hj)),
      unit_pull _ (h a List.mem_cons_self)]

end
end Erdos366.Prefix
