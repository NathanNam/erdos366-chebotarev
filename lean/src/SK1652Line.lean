import H68Source
import SK1643End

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


open Set OAI.NumberTheory.Beal.Profile Erdos366.Rho Erdos366.Sep Erdos366.Raise
open OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Action Erdos366.Cyclic
open scoped NumberField
set_option maxHeartbeats 670000
set_option maxRecDepth 9500

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) {D : Z.ι → Type}
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)] {A : ∀ i, Env (D i)}
    {b : Set ℝ} {X H h w : ℝ} (d₀ : ℝ)

theorem lower1652 {z T : ℝ} (hz : z ≤ T) (hT : Admissible b X (rise 0 T b)) :
    Admissible b X (rise 0 z b) := by
  have H : 0 ≤ (0 : ℝ)-(0+(z-T)) := by linarith
  have h := lower_admissible H hT
  have eq := lower_rectangle (a:=0) b hz
  simp only [sub_zero] at eq
  rw [eq] at h
  exact h

theorem admissible1652 (hh : 0 ≤ h) (hw : h ≤ w) (hwH : w ≤ H)
    (hT : Admissible b X (rise 0 (d₀+H) b)) :
    let δ := (w-h)/2
    let t := d₀ + H/2
    Admissible b X (rise 0 (d₀+w) b) ∧ Admissible b X (rise 0 (d₀+(H-h)) b) ∧
    Admissible b X (rise 0 t b) ∧ Admissible b X (rise 0 (t+δ) b) ∧
    ∀ z ≤ δ, Admissible b X (rise 0 (t+z) b) := by
  intro δ t
  have hH := hh.trans (hw.trans hwH)
  have hd : t+δ ≤ d₀+H := by dsimp [δ,t]; linarith
  exact ⟨lower1652 (add_le_add le_rfl hwH) hT,
    lower1652 (add_le_add le_rfl (sub_le_self _ hh)) hT,
    lower1652 (by dsimp [t]; linarith) hT,lower1652 hd hT,
    fun z hz => lower1652 ((add_le_add le_rfl hz).trans hd) hT⟩

theorem interpolate1652 (hh : 0 ≤ h) (hw : h ≤ w) (hwH : w ≤ H)
    (R : ℝ → Read Z.series A)
    (line : ∀ x ≤ d₀+H, ∀ y ≤ d₀+H, ∀ θ : ℝ,
      Segment Z θ (R x) (R y) (R (Erdos366.Raise.mix θ x y))) :
    let δ := (w-h)/2
    let t := d₀ + H/2
    Segment Z (1/2) (R (d₀+w)) (R (d₀+(H-h))) (R (t+δ)) ∧
    (∀ θ ∈ Icc (0:ℝ) 1, Segment Z θ (R t) (R (t+δ)) (R (t+θ*δ))) ∧
    (∀ u ∈ Icc (0:ℝ) δ, ∀ r ∈ Icc (0:ℝ) δ, ∀ θ ∈ Icc (0:ℝ) 1,
      Segment Z θ (R (t+u)) (R (t+r)) (R (t+((1-θ)*u+θ*r)))) ∧
    ∀ g : ℕ, 0 < g → Segment Z (1/(g:ℝ)^2) (R t) (R (t+δ)) (R (t+δ/(g:ℝ)^2)) := by
  intro δ t
  have ht : t ≤ d₀ + H := by dsimp [t]; linarith
  have hd : t + δ ≤ d₀ + H := by dsimp [δ,t]; linarith
  have interp (x y θ z : ℝ) (hx : x ≤ d₀+H) (hy : y ≤ d₀+H)
      (hz : Erdos366.Raise.mix θ x y = z) : Segment Z θ (R x) (R y) (R z) :=
    hz ▸ line x hx y hy θ
  refine ⟨?_,?_,?_,?_⟩
  · refine interp _ _ _ _ (add_le_add le_rfl hwH)
      (add_le_add le_rfl (sub_le_self _ hh)) ?_
    dsimp only [Erdos366.Raise.mix,t,δ]
    ring
  · intro θ _
    refine interp _ _ _ _ ht hd ?_
    unfold Erdos366.Raise.mix
    ring
  · intro u hu r hr θ _
    refine interp _ _ _ _ ((add_le_add le_rfl hu.2).trans hd)
      ((add_le_add le_rfl hr.2).trans hd) ?_
    unfold Erdos366.Raise.mix
    ring
  · intro g _
    refine interp _ _ _ _ ht hd ?_
    unfold Erdos366.Raise.mix
    ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lower1652
#print axioms Erdos366.Skeleton.Neutral.admissible1652
#print axioms Erdos366.Skeleton.Neutral.interpolate1652
