import IsolateFit
import IsolateJoinMinor

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census
open Chain Volume Join
variable {I J : Type} [Fintype I] [Fintype J] (x y c d : K)

def observe (g : Aut K) (τ : K →ₐ[ℚ] ℂ) (w : Coord n J → ℂ) (i : Coord n J) :=
  (∑ l, w l * τ (monomials J n d (-y) (-c) x g l i)) *
    (Real.exp (tariff J n (archLog (g.symm x) (g.symm y) τ) i) : ℂ)

theorem observe_pad (e : I ↪ J) (g : Aut K) (τ : K →ₐ[ℚ] ℂ)
    (w : Coord n I → ℂ) (i : Coord n I) :
    observe x y c d g τ (pad (columns e n) w) (columns e n i) = observe x y c d g τ w i := by
  unfold observe
  congr 1
  · let a := columns e n
    let fee := fun j => pad a w j * τ (monomials J n d (-y) (-c) x g j (a i))
    have hs : (univ : Finset (Coord n I)).map a ⊆ univ := subset_univ _
    have hz : ∀ j ∈ univ, j ∉ (univ : Finset (Coord n I)).map a → fee j = 0 := by
      intro j _ hj
      have h : j ∉ Set.range a := fun ⟨l,hl⟩ => hj (mem_map.mpr ⟨l,mem_univ _,hl⟩)
      exact (congrArg (· * _) (off_image a w j h)).trans (zero_mul _)
    change (∑ j, fee j) = _
    rw [← sum_subset hs hz,sum_map]
    refine sum_congr rfl ?_
    intro j _
    have he := congrFun (include_monomial (x:=d) (y:=-y) (c:=-c) (d:=x) e g j) (a i)
    change monomials J n d (-y) (-c) x g (a j) (a i) = pad a _ (a i) at he
    rw [on_image] at he
    unfold fee
    rw [on_image,he]
    rfl
  · cases i <;> rfl

def Cuts (T : Slots K M) (n j : ℕ)
    (X : (K →ₐ[ℚ] ℂ) → Supply T n j → Coord n (Move K n j) → ℂ) : Prop :=
  ∀ (g : Aut K) (u : Freq) (k : ℕ), 0 < k → ∀ τ : K →ₐ[ℚ] ℂ,
    let b := fun i => (fixedBatch T n j).delivered i g u.val
    let a := finalOrders (fixedBatch T n j).displaced n g u.val
    Nonempty (Active a k ≃ Active b k) ∧
      ∀ e : Active a k ≃ Active b k, Built (Matrix.of fun i j' : Active a k =>
        observe x y c d g τ (X τ (e i).val) j'.val)

end Census
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.observe_pad
