import P18Basic

/-! Spectral 6.18(a), lines 7750–7768. The divided readings are
precisely the image of the pivot in the added jet layer. -/
namespace Erdos366.Layer
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.Jet
variable {S A ι : Type} [CommRing S] [CommRing A] {m : ℕ}

abbrev Coker (ξ : ι → S) (L : Col S m →ₗ[S] (ι → S)) (k : ι → ℕ) :=
  Target ξ k ⧸ LinearMap.range (requests ξ L k)

variable [DecidableEq ι]

def discard (ξ : ι → S) (L : Col S m →ₗ[S] (ι → S)) (k : ι → ℕ) (i : ι) :
    Coker ξ L (bump k i) →ₗ[S] Coker ξ L k :=
  OneLayer.forget (requests ξ L (bump k i)) (dropAt ξ k i)

theorem discard_surjective (ξ : ι → S) (L : Col S m →ₗ[S] (ι → S)) (k : ι → ℕ) (i : ι) :
    Function.Surjective (discard ξ L k i) :=
  OneLayer.forget_surjective (requests ξ L (bump k i)) (dropAt ξ k i) (drop_surj ξ k i)

def new_pivot (ξ : ι → S) (reg : ∀ i, IsRegular (ξ i))
    (L : Col S m →ₗ[S] (ι → S)) (k : ι → ℕ) (i : ι) :=
  OneLayer.pivot (requests ξ L (bump k i)) (dropAt ξ k i)
    (atLayer (x := ξ) k i (reg i).left)

theorem pivot_readings (ξ : ι → S) (θ : ι → S →+* A)
    (reg : ∀ i, IsRegular (ξ i)) (ker : ∀ i x, θ i x = 0 ↔ ξ i ∣ x)
    (L : Col S m →ₗ[S] (ι → S)) (k : ι → ℕ) (i : ι) (a : S) :
    mk (ξ i) 1 a ∈ LinearMap.range (new_pivot ξ reg L k i) ↔
      θ i a ∈ readings ξ θ L k i := by
  have same (y : S) : mk (ξ i) 1 y = mk (ξ i) 1 a ↔ θ i a = θ i y := by
    rw [← sub_eq_zero,← map_sub,mk_zero_iff,pow_one,← ker,map_sub,sub_eq_zero,eq_comm]
  have key (c : Col S m) (hc : requests ξ L k c = 0)
      (y : S) (hy : L c i = ξ i ^ k i * y) :
      new_pivot ξ reg L k i ⟨c,hc⟩ = mk (ξ i) 1 y :=
    atLayer_reduce (x := ξ) k i (reg i).left (L c) y hc hy
  constructor
  · rintro ⟨⟨c,hc⟩,he⟩
    have hc' : requests ξ L k c = 0 := hc
    obtain ⟨y,hy⟩ := (req_zero ξ L k c).mp hc' i
    exact ⟨c,y,hc',hy,(same y).mp ((key c hc' y hy).symm.trans he)⟩
  · rintro ⟨c,y,hc,hy,he⟩
    exact ⟨⟨c,hc⟩,(key c hc y hy).trans ((same y).mpr he)⟩

end
end Erdos366.Layer
