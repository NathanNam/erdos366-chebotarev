import SK1797End
import SK1798End
import SK1800End
import SK1598End
import SK1595End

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


open Erdos366.QuotientTerm Erdos366.RawPacket
open Erdos366.ShadowAngles (ambient)
open WindowPrice Global366.GainLink.Packet
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
variable (sys : System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀

theorem install1802 (current : ↥(D₀).positiveMass → Labels E L)
    (r : Run1530 D₀ sys p₀ pr cap Z C shape current G)
    (hu : layoutRun1782 D₀ sys p₀ pr cap Z C shape current r)
    (t : List (Move1493Wide D₀ G cap)) (ht : t.length < G) (j : Fin (G^2))
    (hg : 1 ≤ Real.log G) (hd : 40*depth shape ≤ G) :
    let p := separated1598 d (retain1595 d Y₀
      (schedule1530 D₀ sys p₀ pr cap Z C shape current r t j).p)
    currentBands d p →
    ∃ U : Appendix1784 d p, cheap1785 d p U sys.C sys.v₀ 0 (amount1787 E r.tree G) ∧
      let P' := augment1784 d p U
      jetSupply d (first d P') P'.κ₀ (own d P') (currentOnly d P') := by
  intro p hc
  let cell : ∀ (_ : Fin p.A) (_ : ↥d.positiveMass), Cell1504 G r.δ p.tag ambient r.tree :=
    fun a i => liveCell1552 D₀ sys p₀ pr cap Z C shape current r t j a
      (letters1595 d Y₀ (.inl (.inl i)))
  have ok (a : Fin p.A) (i : ↥d.positiveMass) :=
    cell1799 (cell a i)
      (live1798 D₀ sys p₀ pr cap Z C shape current r hu t ht j a
        (letters1595 d Y₀ (.inl (.inl i)))) r.ord hg
  obtain ⟨U,pay,links⟩ := compose1800 d p sys _ (amountPos1787 E r.tree G).le cell ok
  refine ⟨U,pay,?_⟩
  intro P'
  have down := down1798 D₀ sys p₀ pr cap Z C shape current r ((Nat.zero_le _).trans_lt ht) hd
  have loss : jetLoss d = 3 ^ depth r.tree := loss1794 d r.tree r.tree r.sep r.level rfl
  exact supply1797 (δ:=r.δ) d P' hc r.sep r.all loss rfl r.ord r.labels₀ down
    (fun a i => ⟨cell a i,links a i⟩)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.install1802
