import IsolateIndex
import IsolateNormCompact
import IsolateJoinRank

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census
variable (T : Slots K M) (B : Axis T → Net.System K n)
  (E : ∀ q, Index T q (B q) j)

def gather : (Σ q, Coord n (B q).S) ↪ Supply T n j where
  toFun i := (E i.1).row i.2
  inj' := by
    rintro ⟨q,i⟩ ⟨p,a⟩ h
    have hq : q = p := ((E q).row_axis i).symm.trans
      ((congrArg (clusterOf T) h).trans ((E p).row_axis a))
    subst p
    exact congrArg (Sigma.mk q) ((E q).row.injective h)

include E in
theorem fit (hj : 0 < j) (h : ∀ q, Function.Injective (B q).r) :
    Nonempty (Masked.Fit T B j) := by
  have hd : ∀ q p, q ≠ p → ∀ i a, (E q).col i ≠ (E p).col a := by
    intro q p hqp i a he
    apply hqp
    rw [← (E q).col_axis i,he,(E p).col_axis]
  obtain ⟨r,hr,ht⟩ := Join.glueRanks (fun q => (E q).col) (fun q => (B q).r) h hd
  exact ⟨⟨gather T B E,fun q => (E q).col,r,hr,ht,
    fun g u => (E (axis T g)).sourceSupport hj g u rfl,
    fun g u => (E (axis T g)).targetSupport hj g u rfl⟩⟩

open Ortho
variable {ζ u : K}
theorem fit_masks (hz : ζ^2+ζ+1=0) (u t : K) (d₀ : Listing (Aut K))
    (he : Even n) (hj : 0 < j) :
    Nonempty (Masked.Fit T (Masked.block T ζ u t n j d₀) j) := by
  let A := Masked.block T ζ u t n j d₀
  have e (q : Axis T) : Nonempty (Index T q (A q) j) := by
    obtain ⟨f,hf⟩ := registration T q n j (1-u) (ζ-ζ^2*u) (firstC ζ u t) (secondC ζ u t) d₀ hj he
    exact ⟨⟨f,hf⟩⟩
  exact fit T A (fun q => Classical.choice (e q)) hj
    (fun q => (Net.all_events (fixed_det hz u t) (ownerProfile T q) label d₀ hj he).1)

theorem compact (hz : ζ^2+ζ+1=0) (hu : u ≠ 0) (σ : K →+* ℂ)
    (d₀ : Listing (Aut K)) (he : Even n) (hn : 1 ≤ n) (hj : 0 < j) :
    Nonempty (LiftChain.Compact T (1-u) (ζ-ζ^2*u) n j (Masked.factor K j) 1) :=
  Masked.compact_of_fit T hz hu σ d₀ he hn hj (fun t => fit_masks T hz u t d₀ he hj)

end Census
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.fit
#print axioms Census.fit_masks
#print axioms Census.compact
