import X19Transport

namespace Erdos366.Diagonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
    {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
    {r : Type} [Fintype r]

variable {Y T₁ T₂ : ι → Type}
  [∀ i, Finite (Y i)] [∀ i, CommRing (Y i)]
  [∀ i, Finite (T₁ i)] [∀ i, CommRing (T₁ i)]
  [∀ i, Finite (T₂ i)] [∀ i, CommRing (T₂ i)]

/-- Transport two successive readings across a commuting square at any
floor. Equality of actions on a common large set is sufficient. -/
theorem pull_square (b : Plane) (P : Probe L I T₂)
    (e : ∀ i, Y i →+ X i) (d : ∀ i, T₁ i →+ T₂ i)
    (f : ∀ i, X i →+ T₂ i) (g : ∀ i, Y i →+ T₁ i)
    (h : ∀ᶠ i in u, ∀ y, f i (e i y) = d i (g i y)) :
    (P.pull b f).pull b e = (P.pull b d).pull b g := by
  have he (Ω : World L) (x : Ω.Val Y) :
      Ω.Has ((P.pull b f).pull b e) x ↔ Ω.Has ((P.pull b d).pull b g) x := by
    rw [World.has_pull,World.has_pull,World.has_pull,World.has_pull]
    refine and_congr_right fun hx => ?_
    rw [and_iff_right (BProbe.tap_map hx (fun i z => e i z)),and_iff_right (BProbe.tap_map hx (fun i z => g i z))]
    exact ⟨fun a => a.congr (h.mono fun _ hi => funext fun _ => hi _),
      fun a => a.congr (h.mono fun _ hi => funext fun _ => (hi _).symm)⟩
  exact le_antisymm (Probe.le_iff.mpr fun Ω x => (he Ω x).mpr)
    (Probe.le_iff.mpr fun Ω x => (he Ω x).mp)

theorem pull_list {δ : Type} (b : Plane) (e : ∀ i, Y i →+ X i)
    (P : Probe L I X) (Q : Probe L I Y) (A : δ → Probe L I X) (B : δ → Probe L I Y)
    (h₀ : P.pull b e = Q) (h : ∀ i, (A i).pull b e = B i) (l : List δ) :
    (l.foldr (fun i R => R ⊔ A i) P).pull b e = l.foldr (fun i R => R ⊔ B i) Q := by
  induction l with
  | nil => exact h₀
  | cons i l ih => rw [List.foldr_cons,Probe.pull_sup,h,ih,List.foldr_cons]

end
end Erdos366.Diagonal
