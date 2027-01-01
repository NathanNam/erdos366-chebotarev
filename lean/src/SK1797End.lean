import SK1781End
import SK1794End
import SK1795End
import SK1796End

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


open Global366.GainLink.Packet
open Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile
open Erdos366.DriftGate Erdos366.QuotientTerm Erdos366.CoordinateGate Erdos366.MarkerGate
open Erdos366.RingGate Erdos366.Product
open MeasureTheory Set
open scoped NumberField BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000
open Erdos366.BaseChange Erdos366.RawPacket
open WindowPrice
variable {δ : 𝓞 E} {I : Sector} {t : Tree L Unit}

theorem supply1797 (p : Plan d G)
    (hc : currentBands d p) (sep : Erdos366.SameGate.Separate t) (all : ∀ l, occurs l t)
    (loss : jetLoss d = 3 ^ depth t) (ho : p.out = rootSector t)
    (ord : Ordered I t) (lab : labels p.tag t) (down : Downward G t d.depth)
    (links : ∀ (α : Fin p.A) (i : ↥d.positiveMass),
      ∃ b : Cell1504 G δ p.tag I t, linked1795 d b p α i) :
    jetSupply d (first d p) p.κ₀ (own d p) (currentOnly d p) := by
  apply supply1781 d (first d p) p.κ₀ p.pos (own d p) (currentOnly d p)
  intro v κ hκ Z s T hs hT lim g a b run i j hj D dl dh H α k c bg
  obtain ⟨w,B,count,size,cover⟩ := cover1794 d p hc t sep all i g a b run hκ D dl dh
  have hH : 0 ≤ H := div_nonneg hT (by unfold jetLoss; positivity)
  have hU : H ≤ T / 3^depth t := by unfold H; rw [loss]
  have each (β : Fin p.A) :
      ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ ∀ l m : ℕ,
      max 1 (Fintype.card L) + N - 1 ≤ l → l < m → N ≤ v.resPrime.val^(m-l) →
      D.hi * H ≤ top v.resPrime N l m ∧
      ∀ k, jet1559 (first d p) Z g j l m D H ((first d p).value β k c) ≤
        (bg + own d p β i T).read Z := by
    obtain ⟨cell,link⟩ := links β i
    exact one1795 d Z g cell p β i link rfl ho ord lab down D w B s T H j hκ hs hT lim hH hU
      count size cover
  filter_upwards [eventually_all.mpr each] with N hN
  intro hn l m hl hm hp
  have he := ((hN α).2 l m hl hm hp).1
  have hval := fun β => ((hN β).2 l m hl hm hp).2 k
  exact ⟨hval α,literal1796 d p Z g i k bg T D H j N l m hκ hj
    (order212 d i.val g (d.mesh.z a)) hn hl hm hH he hval α⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.supply1797
