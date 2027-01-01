import SK417End
import OAI.NumberTheory.Beal.Sensor.Bracket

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


open Gauss PowerPrice Finset WindowPrice
variable {K X J F L B : Type} [Field K] [Field F] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J (Fin 2) N) (b : ℝ) (R : Rig F (P.Assign b) P.Term)
    [CommRing L] [Field B] (φ : MvPolynomial (Var (P.Assign b) P.Term) F →+* L)
    (ψ : L →+* B) (v : AbsoluteValue B ℝ) {q : ℝ}
set_option maxHeartbeats 10500000
set_option maxRecDepth 16000

def slot430 (l : Fin 2) (j : Fin N) (x : P.Assign b) :=
  ((P.win l).x (x.1 (P.page l j)),x.2 ⟨l,j.castSucc,P.core l⟩)

def path430 (u : Fin N → L) (i : Fin 2) (t : P.Term i) : B :=
  ψ (variables408 P b φ u i t)

def z430 (i : Fin 2) (j : Fin N) : B :=
  ψ (φ (MvPolynomial.X (.inl ⟨i,j.succ,some (P.core i)⟩)))

theorem main430 (u : Fin N → L) (i : Fin 2) (x : P.Assign b) :
    ψ (R.signal (φ.comp MvPolynomial.C) (variables408 P b φ u) i x) =
      R.signal (ψ.comp (φ.comp MvPolynomial.C)) (path430 P b φ ψ u) i x := by
  simp only [Rig.signal, map_sum, map_mul, RingHom.comp_apply, path430]

theorem local430 (i l : Fin 2) (r : Fin (N+1) → Lˣ) (t : Fin N → Lˣ)
    (u g : Fin N → L) (d : B)
    (Y : P.Assign b → L) (a : P.Assign b → Fin N → L)
    (hY : ∀ x, Y x - R.signal (φ.comp MvPolynomial.C) (variables408 P b φ u) i x =
      ∑ j, debit408 (edge333 P b φ i) r t u g j * a x j)
    (ha : ∀ j x y, slot430 P b l j x = slot430 P b l j y → ψ (a x j) = ψ (a y j))
    (hA : ∀ j x, v (ψ (a x j)) ≤ q)
    (hz : ∀ j, v (z430 P b φ ψ i j) = 1)
    (hd : d ≠ 0) (hi : v d⁻¹ ≤ q)
    (hs : splits414 v ψ (edge333 P b φ i) r t u g q) :
    ∃ U : Fin N → 𝓞 K → Seed b → B,
      (∀ x, ψ (Y x) = R.signal (ψ.comp (φ.comp MvPolynomial.C))
        (path430 P b φ ψ u) i x + ∑ j, path430 P b φ ψ u i (j.succ,some (P.core i)) * d *
          U j (slot430 P b l j x).1 (slot430 P b l j x).2) ∧
      ∀ j x, v (U j (slot430 P b l j x).1 (slot430 P b l j x).2) < 1 := by
  let G (j : Fin N) (s : 𝓞 K × Seed b) :=
    if h : ∃ x, slot430 P b l j x = s then ψ (a h.choose j) else 0
  have hG (j : Fin N) (x : P.Assign b) : G j (slot430 P b l j x) = ψ (a x j) := by
    unfold G
    split
    · rename_i h
      exact ha _ _ _ h.choose_spec
    · exact False.elim (by rename_i h; exact h ⟨x,rfl⟩)
  let e := edge333 P b φ i
  let U := fun j (w : 𝓞 K) (k : Seed b) =>
    via414 ψ e r t u g j (z430 P b φ ψ i j) d (G j (w,k))
  have h (j : Fin N) (x : P.Assign b) := hs j (z430 P b φ ψ i j) d
    (G j (slot430 P b l j x)) (hz j) hd hi (by rw [hG]; exact hA j x)
  refine ⟨U,?_,fun j x => (h j x).2⟩
  intro x
  have h₀ := congrArg ψ (hY x)
  rw [map_sub,main430,map_sum] at h₀
  rw [add_comm,← sub_eq_iff_eq_add,h₀]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,← hG j x]
  have he : path430 P b φ ψ u i (j.succ,some (P.core i)) =
      ψ (prefix407 e u j.succ) * z430 P b φ ψ i j := by
    unfold path430 variables408
    rw [map_mul]
    rfl
  rw [he]
  exact (h j x).1

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.slot430
#print axioms Erdos366.Skeleton.Neutral.path430
#print axioms Erdos366.Skeleton.Neutral.z430
#print axioms Erdos366.Skeleton.Neutral.main430
#print axioms Erdos366.Skeleton.Neutral.local430
