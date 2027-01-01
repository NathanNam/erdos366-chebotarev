import N64Shift

namespace Erdos366.Drop
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {R : Type} [CommRing R] (C : Coeff u R X)
variable {r s t : Type} [Fintype r] [Fintype s] [Fintype t]
variable {p : Nat.Primes} {z : Tilt p} {n : ℕ}
variable (B : Coeff u (prism p).A X) {F : BProbe L I X}
variable {U W : Submodule (Trunc p z n) (r → (Trunc p z n))}

variable {B} {a : ℝ} (H : Model B F z n a)
variable (hu : U.FG) (hw : W.FG)

/-- (prism p).A statement on arbitrary probes at the given floor. The matrix bound
and each of the three identities refer to this same family. -/
structure FromColumns (H : Model B F z n a) (hu : U.FG) (b : Plane) : Prop where
  presentation : ∃ (k : ℕ) (M : Matrix r (Fin k) (prism p).A),
    LinearMap.range (redMatrix p z n M) = U
  greatest : ∀ {s : Type} [Fintype s] (M : Matrix r s (prism p).A),
    Submodule.span (Trunc p z n) (Set.range (fun j => red p z n r (M.col j))) = U →
    ∀ Q, Q ≤ moved H hu b ↔ Q ≤ Probe.pi (fun _ : r => F.raw.shift b) ∧
      ∀ j, Q.pull b (column B (M.col j)) ≤ Probe.tap b
  capacity : (moved H hu b).cap b =
    BProbe.scale u I (dlength p z n ((r → (Trunc p z n)) ⧸ U) * a)
  sum : ∀ {W : Submodule (Trunc p z n) (r → (Trunc p z n))} (hw : W.FG),
    moved H (hu.sup hw) b = moved H hu b ⊓ moved H hw b
  intersection : ∀ {W : Submodule (Trunc p z n) (r → (Trunc p z n))} (hw : W.FG),
    moved H (fg_meet H.ne hu hw) b = moved H hu b ⊔ moved H hw b
  pull : ∀ {s : Type} [Fintype s] (M : Matrix r s (prism p).A),
    (moved H hu b).pull b (actM B M) =
      moved H (fg_preimage H.ne hu (redMatrix p z n M)) b

theorem from_columns (b : Plane) : FromColumns H hu b where
  presentation := red_exists hu
  greatest := by
    intro s _ M hm Q
    rw [moved_test H hu b M ((red_range _).trans hm)]
    exact and_congr_left fun _ => by
      rw [← shift_pi]
      rfl
  capacity := moved_cap H hu b
  sum := by
    intro W hw
    rw [moved,cut_sum H hu hw,BProbe.raw_inf,Probe.shift_inf]
    rfl
  intersection := by
    intro W hw
    rw [moved,cut_intersection H hu hw,BProbe.raw_sup,Probe.shift_sup]
    rfl
  pull := by
    intro s _ M
    rw [moved,pull_shift_zero,← BProbe.raw_pull,pull_cut H hu M]
    rfl

end
end Erdos366.Drop
