import SK1891End
import SK1892End
import SK1804End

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


section
open Erdos366.DriftGate Erdos366.QuotientTerm Erdos366.SourceCost Erdos366.Paths
open Erdos366.RawPacket (occurs)
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1883 d sys p₀ pr cap Z C shape current G)

theorem down1798Split (hg : 0 < G) (hd : 40*depth shape ≤ G) : Downward G r.tree d.depth := by
  obtain ⟨small,pad⟩ := fit_padding hg r.ready.1 hd
  exact down_tree r.aligned r.centered r.ord r.sep r.all (fun l => congrFun r.level l)
    small (by rw [r.dep]; exact pad)

end

section
open Erdos366.DriftGate Erdos366.QuotientTerm Erdos366.SourceCost Erdos366.Paths
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1883 d sys p₀ pr cap Z C shape current G)
set_option maxRecDepth 22500
set_option maxHeartbeats 3600000

theorem live1798Split (hu : layoutRun1883 d sys p₀ pr cap Z C shape current r)
    (t : List (Move1493Wide d G cap)) (ht : t.length < G) (j : Fin (G^2)) :
    let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
    ∀ (a : Fin q.p.A) (i : Alphabet d),
      let c := liveCell1552Split d sys p₀ pr cap Z C shape current r t j a i
      built1778 c.leaf r.δ Erdos366.ShadowAngles.ambient r.tree c.B c.back c.body c.out := by
  intro q a i
  let v := pre1885 d sys p₀ pr cap Z C shape current r t j
  let f := word1509Wide d p₀ t v (a,i)
  let g := frames1857 r.B (letter1518 d ∘ f) r.F r.M
    (toFrame1505 (r.start (reserveIndex1513 d f))) (t.length + 1)
  have h : layoutFrame1782 g := by
    unfold g
    rw [frames1857,dite_eq_left ht,inside1857,dite_eq_left (Nat.lt_succ_self _)]
    exact hu _ _
  exact h

end

section
open Erdos366.QuotientTerm Erdos366.RawPacket
open Erdos366.ShadowAngles (ambient)
open WindowPrice Global366.GainLink.Packet
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
variable (sys : System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀

theorem install1802Split (current : ↥(D₀).positiveMass → Labels E L)
    (r : Run1883 D₀ sys p₀ pr cap Z C shape current G)
    (hu : layoutRun1883 D₀ sys p₀ pr cap Z C shape current r)
    (t : List (Move1493Wide D₀ G cap)) (ht : t.length < G) (j : Fin (G^2))
    (hg : 1 ≤ Real.log G) (hd : 40*depth shape ≤ G) :
    let p := separated1598 d (retain1595 d Y₀
      (schedule1883 D₀ sys p₀ pr cap Z C shape current r t j).p)
    currentBands d p →
    ∃ U : Appendix1784 d p, cheap1785 d p U sys.C sys.v₀ 0 (amount1787 E r.tree G) ∧
      let P' := augment1784 d p U
      jetSupply d (first d P') P'.κ₀ (own d P') (currentOnly d P') := by
  intro p hc
  let cell : ∀ (_ : Fin p.A) (_ : ↥d.positiveMass), Cell1504 G r.δ p.tag ambient r.tree :=
    fun a i => liveCell1552Split D₀ sys p₀ pr cap Z C shape current r t j a
      (letters1595 d Y₀ (.inl (.inl i)))
  have ok (a : Fin p.A) (i : ↥d.positiveMass) :=
    cell1799 (cell a i)
      (live1798Split D₀ sys p₀ pr cap Z C shape current r hu t ht j a
        (letters1595 d Y₀ (.inl (.inl i)))) r.ord hg
  obtain ⟨U,pay,links⟩ := compose1800 d p sys _ (amountPos1787 E r.tree G).le cell ok
  refine ⟨U,pay,?_⟩
  intro P'
  have down := down1798Split D₀ sys p₀ pr cap Z C shape current r ((Nat.zero_le _).trans_lt ht) hd
  have loss : jetLoss d = 3 ^ depth r.tree := loss1794 d r.tree r.tree r.sep r.level rfl
  exact supply1797 (δ:=r.δ) d P' hc r.sep r.all loss rfl r.ord r.labels₀ down
    (fun a i => ⟨cell a i,links a i⟩)

end

section
open Erdos366.QuotientTerm Erdos366.RawPacket
open Erdos366.ShadowAngles (ambient)
open WindowPrice Global366.GainLink.Packet
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
variable (sys : System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀

theorem patch1803Split (current : ↥(D₀).positiveMass → Labels E L)
    (q : ∀ G : ℕ, Plan d G) (geo : geometry d q)
    (live : ∀ᶠ G : ℕ in atTop, ∃ (r : Run1883 D₀ sys p₀ pr cap Z C shape current G)
      (t : List (Move1493Wide D₀ G cap)) (j : Fin (G^2)),
      layoutRun1883 D₀ sys p₀ pr cap Z C shape current r ∧ t.length < G ∧
      q G = separated1598 d (retain1595 d Y₀
        (schedule1883 D₀ sys p₀ pr cap Z C shape current r t j).p)) :
    ∃ u : ∀ G : ℕ, Appendix1784 d (q G),
      (∀ᶠ G : ℕ in atTop, let p := augment1784 d (q G) (u G); jetSupply d (first d p) p.κ₀ (own d p) (currentOnly d p)) ∧
      ∀ k : ℕ, ∀ᶠ G : ℕ in atTop, ∃ e : ℝ,
        cheap1785 d (q G) (u G) sys.C sys.v₀ 0 e ∧
        (Fintype.card (Current d):ℝ) * e / ((batch G:ℝ) * (q G).out.mass) ≤ tiny k G ∧
        (Fintype.card (Alphabet d):ℝ) * e / ((batch G:ℝ) * (q G).out.mass) ≤ tiny k G := by
  obtain ⟨_,_,_,bands⟩ := geo.1
  let ok := fun (G : ℕ) (U : Appendix1784 d (q G)) =>
    (let p := augment1784 d (q G) U; jetSupply d (first d p) p.κ₀ (own d p) (currentOnly d p)) ∧
    ∃ t : Tree L Unit, depth t ≤ depth shape ∧
      Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector t) ∧
      (rootSector t).mass ≤ (q G).out.mass ∧
      cheap1785 d (q G) U sys.C sys.v₀ 0 (amount1787 E t G)
  have existsU : ∀ᶠ G : ℕ in atTop, ∃ U, ok G U := by
    filter_upwards [live,bands,Erdos366.UniformStep.log_large 1,eventually_ge_atTop (40*depth shape)]
      with G steps band hg hd
    obtain ⟨r,t,j,layout,ht,eq⟩ := steps
    have hc := band.1
    unfold ok
    rw [eq] at hc ⊢
    obtain ⟨U,pay,jets⟩ := install1802Split d sys p₀ pr cap Z C shape current r layout t ht j hg hd hc
    exact ⟨U,jets,r.tree,r.dep.le,r.centered,le_rfl,pay⟩
  let u := fun G => if h : ∃ U, ok G U then h.choose else
    (⟨fun _ _ => 0,fun _ _ => Test.all_zero _,fun _ _ => rfl⟩ : Appendix1784 d (q G))
  have good : ∀ᶠ G : ℕ in atTop, ok G (u G) := by
    filter_upwards [existsU] with G h
    unfold u
    rw [dite_eq_left h]
    exact h.choose_spec
  refine ⟨u,good.mono (fun _ h => h.1),?_⟩
  intro k
  filter_upwards [good,small1787 E shape (Fintype.card (Current d)) k,
    small1787 E shape (Fintype.card (Alphabet d)) k] with G data firstBound allBound
  obtain ⟨t,dep,cent,mass,pay⟩ := data.2
  exact ⟨_,pay,firstBound t dep cent _ mass,allBound t dep cent _ mass⟩

end

section
open Erdos366.Skeleton.Prime
set_option maxHeartbeats 2600000
set_option maxRecDepth 28000

theorem framed1804Split (primes : SplitIntervals1876) : framed7211496 := by
  intro E _ _ _ hi x y _ n _ _ P S L _ _ _ d _ pr cap hp
  obtain ⟨sys,hf,K,p₀,Z,C,shape,current,_,seq,rep,hC,scale,drift,_,_,_,cur,q,
    cost,_,live⟩ := witness1783Split d pr cap hi primes hp
  have old := reserve1768Split d sys p₀ pr cap Z C shape current K rep seq hC hp scale
    drift cur q (by
      filter_upwards [live] with G runs
      obtain ⟨r,t,j,h,u,_,ht,eq⟩ := runs
      exact ⟨r,t,j,h,u,ht,eq⟩)
  obtain ⟨u,jets,small⟩ := patch1803Split d sys p₀ pr cap Z C shape current q old.1 (by
    filter_upwards [live] with G runs
    obtain ⟨r,t,j,_,_,layout,ht,eq⟩ := runs
    exact ⟨r,t,j,layout,ht,eq⟩)
  refine ⟨sys,hf,p₀,(fun G => augment1784 d (q G) (u G)),seq,
    ⟨geometry1784 d q u old.1,reserve1788 d sys pr q u old.2 ?_,jets⟩,
    cost1801 d sys p₀ pr q u cost ?_⟩
  · intro k
    filter_upwards [small k] with G h
    obtain ⟨e,pay,firstBound,_⟩ := h
    exact ⟨e,pay,firstBound⟩
  · intro k
    filter_upwards [small k] with G h
    obtain ⟨e,pay,_,allBound⟩ := h
    exact ⟨e,pay,allBound⟩

end

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.down1798Split
#print axioms Erdos366.Skeleton.Neutral.live1798Split
#print axioms Erdos366.Skeleton.Neutral.install1802Split
#print axioms Erdos366.Skeleton.Neutral.patch1803Split
#print axioms Erdos366.Skeleton.Neutral.framed1804Split
