import SK337End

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


variable {m N : ℕ} (n : ℕ) (D ω : ℂ) (s : State294)
local notation "cycle₀" => Fin (2*(m+1))

theorem path448 (ds : List Link295) (p : Fin ds.length → cycle₀)
    (y : Fin (ds.length+1) → Raw337 ℂ)
    (h : y (Fin.last ds.length) = ⟨s.x,s.u,s.v⟩)
    (e : ∀ j : Fin ds.length, y j.castSucc =
      act337 (m:=m) n D ω (ds.get j) (y j.succ) (p j)) :
    y 0 = run337 (m:=m) n D ω s ds p := by
  induction ds with
  | nil => exact h
  | cons d ds ih =>
    have hf := ih (fun j => p j.succ) (fun j => y j.succ) h (fun j => e j.succ)
    rw [run337,← hf]
    exact e 0

theorem list448 (ds : List Link295) (p : Fin N → cycle₀)
    (y : Fin (N+1) → Raw337 ℂ) (hl : ds.length = N)
    (h : y (Fin.last N) = ⟨s.x,s.u,s.v⟩)
    (e : ∀ j : Fin N, y j.castSucc =
      act337 (m:=m) n D ω (ds.get (Fin.cast hl.symm j)) (y j.succ) (p j)) :
    y 0 = run337 (m:=m) n D ω s ds (fun j => p (Fin.cast hl j)) := by
  subst N
  exact path448 n D ω s ds p y h e

theorem compose448 {A : Type} [CommRing A] (p q a b : A) (y : Raw337 A) :
    twist337 (p*a) (q*b) y = twist337 p q (twist337 a b y) := by
  simp only [twist337,Raw337.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.path448
#print axioms Erdos366.Skeleton.Neutral.list448
#print axioms Erdos366.Skeleton.Neutral.compose448
