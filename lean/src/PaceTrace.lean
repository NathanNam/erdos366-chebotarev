import PaceSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Use the very same order profile, 192 trace and monomial rows as
the one-mark target. One class per label suffices for these level
identities. No availability of a scalar source is postulated here. -/
namespace Global366.SlotEnergy.Component.Interlace
open Module Exterior SymStep GainLink.Packet
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {K : Type} [Field K] [NumberField K] {x y c d : K} {n : ℕ}

abbrev Freq := {u : ℝ // 0 < u}
def traceSpec (u : Freq) : Spec where
  a := orderAt (1/u.val)
  b := orderAt (1/u.val)
  t := (Trace.cut 192 u.val).toNat
  ha := le_rfl
  hb := by
    have h := Trace.order_le_twice (X:=192) (by norm_num) u.property
    omega

def quiet : Spec := ⟨0,0,0,le_rfl,le_rfl⟩

abbrev Samples (K : Type) [Field K] [NumberField K] := Aut K × Freq

def profile (inside : Aut K → Prop) (z : Samples K) : Spec :=
  if inside z.1 then traceSpec z.2 else quiet

def label (z : Samples K) := z.1

def mono (n : ℕ) (x y c d : K) (g : Aut K) :=
  powerMatrix n (g.symm x) (g.symm y) (g.symm c) (g.symm d)

theorem mono_free (n : ℕ) (hd : x*d-y*c=1) (g : Aut K) :
    LinearIndependent K (mono n x y c d g).row := by
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  have he : g.symm x*g.symm d - g.symm y*g.symm c = 1 := by
    rw [← map_mul,← map_mul,← map_sub,hd,map_one]
  change (mono n x y c d g).det ≠ 0
  rw [mono,powerMatrix_det,he,one_pow]
  exact one_ne_zero

def frames (n : ℕ) (hd : x*d-y*c=1) (g : Aut K) :=
  basisOfPiSpaceOfLinearIndependent (mono_free n hd g)

theorem frames_eq (n : ℕ) (hd : x*d-y*c=1) (g : Aut K) :
    ⇑(frames n hd g) = (mono n x y c d g).row := by
  simp [frames]

theorem trace_end {J : ℕ} (hj : 0 < J) (he : Even n) (hd : x*d-y*c=1)
    (order : Listing (Aut K)) (inside : Aut K → Prop)
    (g : Aut K) (hg : inside g) (u : Freq) (k : ℕ) :
    evolve (frames n hd) (profile inside) label (g,u) k
      (if k ≤ n*(Trace.cut 192 u.val).toNat then ⊤ else ⊥) (schedule order n J J) =
    Submodule.span K {r | ∃ i : Fin (n+1),
      k ≤ Global366.Orders.order n (orderAt (1/u.val)) (Trace.cut 192 u.val).toNat i.val ∧
      (mono n x y c d g).row i = r} := by
  have hx := physical (frames n hd) (profile inside) label order hj he (g,u) k
  rw [show profile inside (g,u) = traceSpec u from ite_eq_left hg,
    show label (g,u) = g from rfl,cut,frames_eq] at hx
  exact hx

theorem off_end {J : ℕ} (hj : 0 < J) (he : Even n) (hd : x*d-y*c=1)
    (order : Listing (Aut K)) (inside : Aut K → Prop)
    (g : Aut K) (hg : ¬inside g) (u : Freq) {k : ℕ} (hk : 0 < k) :
    evolve (frames n hd) (profile inside) label (g,u) k ⊥ (schedule order n J J) = ⊥ := by
  have hx := physical (frames n hd) (profile inside) label order hj he (g,u) k
  rw [show profile inside (g,u) = quiet from ite_eq_right hg,
    ite_eq_right (show ¬ k ≤ quiet.base n by simp [Spec.base,quiet,hk.ne'])] at hx
  exact hx.trans (cut_bot _ _ _ (by
    intro i
    simp [Spec.goal,quiet,Global366.Orders.order,Global366.Orders.offset,hk.ne']))

end
end Global366.SlotEnergy.Component.Interlace
open Global366.SlotEnergy.Component.Interlace
#print axioms frames_eq
#print axioms trace_end
#print axioms off_end
