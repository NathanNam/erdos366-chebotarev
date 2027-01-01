import AK21Margin

namespace Erdos366.ManyBlocks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.HeadBlock Erdos366.TwoBlocks
variable {p : Nat.Primes} {E ι : Type} [Field E] {k m n : ℕ} {S : Type} [CommRing S]

variable [NumberField E] [IsGalois ℚ E] (P : Plan k m) (w : Fin n → ℝ)
  (φ : S →+* (prism p).R E) (X : Bases S P) (Y : UnitBasis S n)
  (τ : ι → Layer.Slot p E) (q r : ι → ℕ) (c : ι → Fin (m+n) → E) [Fintype ι]
local notation "s₀" => testLast k r
local notation "F₀" => frame P φ X
local notation "F₁" => outside φ Y.val Y.property

/-- The last block is peeled off in the actual live-row indexing.
The earlier bound only uses the last offset of the preceding list. -/
theorem append_margin (h : Triangular (P.snoc w) τ r c) (M : ℝ)
    (hm : Margin P φ X (τ ∘ Subtype.val) (q ∘ Subtype.val) (r ∘ Subtype.val) (front s₀ c) M) :
    ∃ N, Margin (P.snoc w) φ (X,Y) τ q r c N := by
  have ho : Ordered τ s₀ c :=
    ⟨h.1,free _ _ _ _ h.2.2,h.2.1⟩
  let L := hurdle τ q s₀ c F₀ F₁ ho
  let N := M + ‖w‖ + |L|
  have le : M ≤ N := by unfold N; linarith only [norm_nonneg w,abs_nonneg L]
  obtain ⟨hk,hM,hx⟩ := hm
  refine ⟨N,Nat.succ_pos _,hM.trans le,?_⟩
  intro t ht
  obtain ⟨hw,hs⟩ := hx t (fun i hi => le.trans (ht i (by omega)))
  obtain ⟨hd,hg⟩ := advance P w t M L hk hM hw ht
  refine ⟨hd,?_⟩
  intro u hu
  rw [frame_snoc, append_sum]
  refine (combine τ q s₀ c F₀ F₁ ho (free_join τ s₀ c ho) _ u).trans ?_
  refine (split_at (earlierBlock τ q s₀ c F₀ ho) (laterBlock τ q s₀ c F₁ ho)
    (prior s₀ c) (shifted P t) (fun i => t k + w i) u (hg u hu)).trans ?_
  exact congrArg₂ (· + ·) (hs u hu)
    (Split.translate (laterBlock τ q s₀ c F₁ ho) w u (t k))

end
end Erdos366.ManyBlocks

