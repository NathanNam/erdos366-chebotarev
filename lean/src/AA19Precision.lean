import AA19Orders
import Z19Recombined
import Z19Uniform

namespace Erdos366.Cells
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
variable {p : Nat.Primes} {β γ : Type}
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open Filter OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
attribute [local instance] Erdos366.Columns.library_profiles
variable [Fintype β] [Fintype γ]

/-- A single root and precision usable at every finite refinement. -/
def Ready (A : Family p β) (q : β → ℕ) (X : ℝ) (L d : ℕ) : Prop :=
  L < d ∧ X ≤ ceiling p L d ∧ ∃ J n : ℕ, 1 ≤ J ∧ 1 ≤ n ∧ J+n-1 ≤ L ∧
    (n:ℝ) ≤ (p.val:ℝ)^(d-L) ∧ (∀ j, q j ≤ J) ∧
    ∀ (γ : Type) (i : Cell A true γ) (z : i.val), (L:ℤ) < (d:ℤ)+z.val.1 ∧
      ∀ x ≤ X, (p.val:ℝ)^z.val.1 * x ≤ (n:ℝ)*Real.log p.val

theorem eventual_precision (A : Family p β) (q : β → ℕ) (X : ℝ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ d : ℕ, Ready A q X L d := by
  let J := Finset.univ.sup q + 1
  obtain ⟨T,hz,hT⟩ := finite_window A
  obtain ⟨n,hn,hX,hL⟩ := uniform_frame p X J T
  refine ⟨J+n-1,fun L hl => ?_⟩
  obtain ⟨d,hd,he,hk,hr⟩ := hL L hl
  refine ⟨d,hd,he,J,n,Nat.succ_pos _,hn,hl,hk,fun j =>
    (Finset.le_sup (f := q) (Finset.mem_univ j)).trans (Nat.le_succ _),?_⟩
  intro γ i z
  have ht : z.val.1 ∈ T := (in_window hz hT i z.property).1
  exact ⟨hr _ ht,hX _ ht⟩

theorem whole_inside (A : Family p β) (c : ℝ → γ) :
    Inside p.val (⋃ i ∈ (Finset.univ : Finset (Cell A true γ)), piece c i) := by
  obtain ⟨D,hD,hr⟩ := inside_interval (q := (p.val:ℝ)) (a := 1) (Read366.pgt p) one_pos
  rw [mul_one] at hD
  exact ⟨D,(iUnion₂_subset fun i _ _ hu => hD hu.1.1),hr⟩

theorem some_cell (A : Family p β) (c : ℝ → γ) :
    (Finset.univ : Finset (Cell A true γ)).Nonempty :=
  ⟨⟨_,c 1,Or.inl ⟨1,⟨le_rfl,Read366.pgt p⟩,rfl⟩⟩,Finset.mem_univ _⟩

end
end Erdos366.Cells
