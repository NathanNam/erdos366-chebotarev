import LevelCore
import LevelMatch

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

open Filter
open scoped Topology
variable {k m : ℕ} {H : ℝ} {x y : K}

/-- Only the common layout and the metric approximation still enter here. -/
def Realizes [IsGalois ℚ K] (T : Slots K M) (x y : K) (H : ℝ) (m j k n : ℕ) : Prop :=
  ∃ (Y : ℕ → ℝ) (hk : 0 < k) (hY : ∀ l, 192 ≤ Y l)
    (F : ∀ l, (fixedBatch T n j).Layout hk (Y l) x y n),
    Tendsto Y atTop atTop ∧
      ∀ N : ℕ, ∃ l ≥ N, Approximable ((fixedBatch T n j).sequence hk
        (dyad_bounds (2*n)).1 (enough T n j k) hY F l) H m

theorem realized_stage [IsGalois ℚ K] {T : Slots K M} (he : Even n) (hn : 0 < n)
    (hj : 0 < j) (hr : Realizes T x y H m j k n) :
    Stage T x y (Dsource/6) H 5 4 m j k n :=
  stage T he hn hj ⟨(cost_exact T he hj).le,hr⟩

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets _root_.Global366.Change RealLocal
open OAI.NumberTheory.Transcendence.Arith Read366 Profile366 Fontaine93 Weighted93

def BlockAt (A : ℤ) : Prop :=
  ∀ (R : Idx → ℂ), (∀ z : ℂ, Read366.evalInt z (coverPoly A) = ∏ i, (z-R i)) →
    ∀ (ζ : ℂ), ζ^2+ζ+1=0 → (∀ i, notReal ζ (R i)) →
    ∀ i : Idx, ∀ j : ℕ, 1 ≤ j →
    ∃ m₀ : ℕ, ∀ M : ℕ, m₀ ≤ M → M.Prime →
    ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
      (e : F →ₐ[ℚ] ℂ) (Z u : F),
    Polynomial.IsSplittingField ℚ F (enlarged A M) →
    e Z = ζ → e u = R i →
    ∃ T : Slots F M, ∀ k : ℕ, 1 ≤ k →
    ∃ (m : ℕ) (H : ℝ), 1 ≤ H ∧
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n → Even n →
      Realizes T (1-u) (Z-Z^2*u) H m j k n

theorem geometry {A : ℤ} (h : BlockAt A) : Geometry A := by
  intro R hr ζ hz ht i
  have hd : 0 ≤ Dsource := Dsource_eq.symm ▸ Spectral93.dplus_nonneg
  refine ⟨Dsource/6,5,4,by positivity,by decide,?_⟩
  intro j hj
  obtain ⟨m₀,hh⟩ := h R hr ζ hz ht i j hj
  refine ⟨m₀,?_⟩
  intro M hm hp F ff nf gf e Z u hf he hu
  obtain ⟨T,hT⟩ := hh M hm hp F e Z u hf he hu
  refine ⟨T,?_⟩
  intro k hk
  obtain ⟨m,H,hH,n₀,hw⟩ := hT k hk
  exact ⟨m,H,hH,n₀,fun n hn hn' hev => realized_stage hev hn' hj (hw n hn hn' hev)⟩

theorem from_blocks (hc : LengthComparison)
    (ha : ∀ a : ℕ, 2^60 < a → a < 2^456 → SideAt (-(a:ℤ)))
    (hb : ∀ a : ℕ, 2^60 < a → a < 2^456 → BlockAt (-(a:ℤ)))
    (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_batches_2592 hc ha (fun a l u => geometry (hb a l u)) scan

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms realized_stage
#print axioms geometry
#print axioms from_blocks
