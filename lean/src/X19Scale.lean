import X19Square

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

variable {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, CommRing (Y i)]

def times (X : ι → Type) [∀ i, CommRing (X i)] (P : ℕ) (i : ι) : X i →+ X i :=
  P • AddMonoidHom.id (X i)

theorem times_pull (b : Plane) (P : ℕ) (Q : Probe L I Y) (f : ∀ i, X i →+ Y i) :
    (Q.pull b f).pull b (times X P) = Q.pull b (fun i => P • f i) := by
  have he (Ω : World L) (x : Ω.Val X) :
      Ω.Has ((Q.pull b f).pull b (times X P)) x ↔ Ω.Has (Q.pull b (fun i => P • f i)) x := by
    rw [World.has_pull,World.has_pull,World.has_pull]
    refine and_congr_right fun hx => ?_
    rw [and_iff_right (BProbe.tap_map hx (fun i z => times X P i z))]
    apply iff_of_eq
    apply congrArg (Ω.Has Q)
    funext i w
    exact map_nsmul (f i) P (x i w)
  exact le_antisymm (Probe.le_iff.mpr fun Ω x => (he Ω x).mpr)
    (Probe.le_iff.mpr fun Ω x => (he Ω x).mp)

theorem times_join {δ : Type} (b : Plane) (P : ℕ) (G : Probe L I X) (hg : Probe.tap b ≤ G)
    (Q : δ → Probe L I Y) (f : δ → ∀ i, X i →+ Y i) (rows : List δ) :
    G ⊔ (rows.foldr (fun j R => R ⊔ (Q j).pull b (f j)) (Probe.tap b)).pull b (times X P) =
      rows.foldr (fun j R => R ⊔ (Q j).pull b (fun i => P • f j i)) G := by
  induction rows with
  | nil => rw [List.foldr_nil,List.foldr_nil,Probe.pull_tap,sup_eq_left.mpr hg]
  | cons j l ih =>
    rw [List.foldr_cons,List.foldr_cons,Probe.pull_sup,← sup_assoc,ih,times_pull]

end
end Erdos366.Diagonal
