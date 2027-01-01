import Y19Extend

namespace Erdos366.Bands
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Diagonal Erdos366.Sep
variable {ι : Type} [Fintype ι] {m : ℕ}
    {p : Nat.Primes} {E : Type} [Field E]

def liftTaps (ι : Type) [Fintype ι] (u : Fin m → Tilt p) (x : Tilt p) :=
  joinVec u (fun _ : ι => x)

theorem taps_join (u : Fin m → Tilt p) (x : Tilt p) (w : Fin m → ((prism p).R E)) (z : ι → ((prism p).R E)) :
    taps (fun j => cutoff p ((prism p).R E) (liftTaps ι u x j)) (joinVec w z) =
    joinVec (taps (fun j => cutoff p ((prism p).R E) (u j)) w) (cutoff p ((prism p).R E) x • z) := by
  funext j
  obtain ⟨i,rfl⟩ := (Fintype.equivFin (Fin m ⊕ ι)).surjective j
  change cutoff p ((prism p).R E) (liftTaps ι u x _) * joinVec w z _ = _
  cases i <;> simp only [liftTaps,joinVec,Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] <;> rfl

variable [NumberField E] [DecidableEq ι] [IsGalois ℚ E]
    (τ : ι → Layer.Slot p E) (q : ι → ℕ)
    (P : ℕ) (a : ι → Fin m → ((prism p).R E)) (F : Coordinates p E m)
    (u : Fin m → Tilt p) (x : Tilt p)

theorem lift_read (w : Fin m → ((prism p).R E)) (z : ι → ((prism p).R E)) :
    requests (parameter τ) (corrected (padRows P a) (padFlag ι F) (liftTaps ι u x)) q
        (joinVec w z) =
      (P : ((prism p).R E)) • requests (parameter τ) (corrected a F u) q w +
        cutoff p ((prism p).R E) x • reduceAt (parameter τ) q z := by
  simp only [requests,corrected,Layer.shifted,LinearMap.comp_apply,LinearEquiv.coe_coe,
    taps_join,padFlag_apply,pad_apply,map_add,map_smul]

theorem lift_range :
    LinearMap.range (requests (parameter τ)
      (corrected (padRows P a) (padFlag ι F) (liftTaps ι u x)) q) =
      factorImage (requests (parameter τ) (corrected a F u) q) P (cutoff p ((prism p).R E) x) := by
  ext y
  rw [factorImage,Submodule.mem_sup]
  constructor
  · rintro ⟨v,rfl⟩
    rw [← split_vec v,lift_read]
    exact ⟨_,⟨oldInput v,rfl⟩,_,⟨reduceAt (parameter τ) q (extraInput v),rfl⟩,rfl⟩
  · rintro ⟨_,⟨w,rfl⟩,_,⟨y,rfl⟩,rfl⟩
    obtain ⟨z,rfl⟩ := reduce_surj (parameter τ) q y
    exact ⟨joinVec w z,lift_read τ q P a F u x w z⟩

end
end Erdos366.Bands
