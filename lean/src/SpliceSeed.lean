import SpliceFrame
import SpliceRead

/-! A constant symmetric list allows the initial physical rows to be the
standard coordinate rows. The change is the observer's frame. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
open Interlace GainLink.Packet

theorem constant_cut {I K : Type} [Fintype I] [Field K] {σ : K →+* ℂ}
    (H : Matrix I I K) (hb : Built (H.map σ)) (m k : ℕ) :
    Built ((Chain.cut H (fun _ => m) k (Equiv.refl I)).map σ) := by
  by_cases hm : k ≤ m
  · let e : Active (fun _ : I => m) k ≃ I :=
      ⟨Subtype.val, fun i => ⟨i,hm⟩,fun _ => rfl, fun _ => rfl⟩
    exact hb.reorder e.symm e.symm
  · apply Built.orthogonal
    ext i _
    exact (hm i.property).elim

variable {K : Type} [Field K] [NumberField K] {x y c d : K}

def first (σ : K →+* ℂ) (n m : ℕ) (hd : x*d-y*c=1) (g : Aut K) :
    Guide (mono n d (-y) (-c) x g) (fun _ => m) (fun _ => m) (fun _ => 0) σ where
  e := Equiv.refl _
  C := mono n x y c d g
  orders _ := rfl
  support _ _ h := (lt_irrefl _ h).elim
  built k := constant_cut _ (mono_volume σ n hd g) m k
  lead i j _ := by
    rw [mono_inv n hd g,Matrix.one_apply]
    by_cases h : i=j <;> simp [h]

def emptyRanks : Option Empty → ℕ := fun _ => 0

theorem seed (σ : K →+* ℂ) (n m : ℕ) (hd : x*d-y*c=1) (g : Aut K) :
    Nonempty (Guide (1 * liftBasis Empty (mono n d (-y) (-c) x g))
       (Sum.elim (fun _ => m) (fun _ => 0))
       (Sum.elim (fun _ => m) (fun _ => 0))
       (blockRank _ emptyRanks) σ) := by
  rw [Matrix.one_mul]
  exact ⟨(first σ n m hd g).pad _ _ (fun _ _ _ => le_rfl)⟩

end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms constant_cut
#print axioms seed
