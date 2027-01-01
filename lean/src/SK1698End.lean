import SK1697End
import SK1692End
import SK1690End
import SK1588End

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


open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder Finset
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 2800000
set_option maxRecDepth 21000
open Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile Erdos366.RawPacket
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

theorem issued1698 (hc : 1 ≤ C)
    (cur : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z₀ C shape current G)
      (t : List (Move1493Wide d G cap)) (j : Fin (G^2)) (ht : t.length < G)
      {v : FinPlace E}, v.resPrime.val = r.p → ∀ {κ : ℝ} (Z : ScaledModel v κ) (hκ : 0 < κ),
    ∀ {I : Type} [Fintype I] (ι : I → Alphabet d),
    let q := schedule1530 d sys p₀ pr cap Z₀ C shape current r t j
    let m : Fin G := ⟨t.length,ht⟩
    let M := fun i : used1689 G t.length => pastRows1682 d t i.val
    let J := filled1689 r.B (t.length+1)
    let τ := fun i : J => extraAut1577 r.B i.val
    let D := older1694 d r.B r.t (picks1509Wide d t j) m hc r.caps hκ
    let V := restrictTo d q.p ι
    let body := liveCell1552 d sys p₀ pr cap Z₀ C shape current r t j
    ∃ P : (Fin q.p.A × I) → Read Z.series (fun _ => V.env),
    (∀ x, (P x).Realizes (fun k =>
      ((body x.1 (ι x.2)).body (Z.series.lab k)).comap (fun y => y x))) ∧
    ∀ heights : Fin q.p.A × I → ℝ, (∀ z, 0 ≤ heights z ∧ heights z ≤ (G:ℝ)^250) →
    ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ ∀ r' s : ℕ,
    max 1 (Fintype.card L)+N-1 ≤ r' → r' < s → N ≤ v.resPrime.val^(s-r') →
    ∀ (z : Fin q.p.A × I) (b : Fin (batch G)),
    let H := heights z
    let X := fun α => signal V α b (ident1615 E I z.2)
    ∀ R : Read Z.series (fun _ => V.env), (∀ x, P x ≤ R) → V.markers.read Z ≤ R →
    (∀ α, key1656 d p₀ t q α < key1656 d p₀ t q z.1 → Read.tap (up H) (fun _ => X α) ≤ R) →
    let y := fun i : used1689 G t.length => key1656 d p₀ t q z.1 i.val
    let o := height1569 (H:=J) d M y
    ∀ (g : Gal(E/ℚ)) i, i ∈ tests1569 d M y τ g →
    (D i).hi * H ≤ Erdos366.Rho.top v.resPrime N r' s ∧
      jet1559 V Z g (o g i) r' s (D i) H (X z.1) ≤ R := by
  filter_upwards [height1588 (depth shape), supplied1690 d p₀] with G size step r t j ht v hv κ Z hκ I fi ι
  intro q m M J τ D V body
  obtain ⟨hg,hd,hD⟩ := size
  obtain ⟨P,hP,marks⟩ := supply1692 d sys p₀ pr cap Z₀ C shape current r t j Z ι hg hd hκ
  refine ⟨P,hP,?_⟩
  intro heights hheight
  let y := fun α (i : used1689 G t.length) => key1656 d p₀ t q α i.val
  let o := fun α => height1569 (H:=J) d M (y α)
  let inds := fun α => Σ g : Gal(E/ℚ), ↥(tests1569 d M (y α) τ g)
  let active := fun α (i : inds α) (x : Fin q.p.A × I) => match i.2.val with
    | .inl c => active185 d i.1 (middle1567 d c.2) (o α i.1 i.2.val) (q.word x.1 c.1.val)
    | .inr _ => True
  have cov := pastCover1697 d sys p₀ pr cap Z₀ C shape current r t j ht hκ hc cur
  have point := fun z : Fin q.p.A × I =>
    marks (fun i : inds z.1 => i.1) (fun i => D i.2.val)
      (fun i => o z.1 i.1 i.2.val) (active z.1) (heights z) (hheight z).1
      (by rw [r.dep]; exact (hheight z).2.trans hD)
      (fun i x hx => cov z.1 i.1 i.2.val i.2.property (x.1,ι x.2) (by
        rcases i with ⟨g,⟨c,hc'⟩⟩
        cases c <;> exact hx))
  have grid := grid1585 d sys p₀ pr cap Z₀ C shape current r t j
  obtain ⟨_,eq,_,lo,_⟩ := prime1585 d sys p₀ pr cap Z₀ C shape current r
  rw [eq,← hv] at lo
  filter_upwards [Filter.eventually_all.mpr point,eventually_ge_atTop 1]
    with N ready hn
  refine ⟨hn,?_⟩
  intro r' s hr hs hpow z b H X R hR hm earlier y' o' g i hi
  obtain ⟨top,raw⟩ := (ready z).2 r' s hr hs hpow
  have energy := top ⟨g,i,hi⟩
  have ok := sizes1569 d M y' τ g i hi
  refine ⟨energy,?_⟩
  have fromRaw := raw R hR hm ⟨g,i,hi⟩
  rcases i with ⟨k,l⟩ | u
  · have hk : k.val.val < t.reverse.length := by rw [List.length_reverse]; exact k.property
    let x := t.reverse[k.val.val]
    have hx : t.reverse[k.val.val]? = some x := List.getElem?_eq_getElem hk
    have hp := (tall1568 d M y' g (Finset.inl_mem_disjSum.mp hi)).2
    have heq : M k = x.M := by simp [M,pastRows1682,past1497,hx]
    rw [heq] at hp
    refine step Z lo t q ι z b grid g (D (.inl (k,l))).lo (D (.inl (k,l))).hi H (middle1567 d l)
      (o' g (.inl (k,l))) N r' s hκ ok.1 hn
      ((Nat.sub_le_sub_right (Nat.add_le_add_right ok.2 N) 1).trans hr) hs
      (D (.inl (k,l))).pos (hheight z).1 energy R earlier (.inr ⟨k.val,x,hx,hp,?_⟩)
    intro α ha
    exact fromRaw (α,z.2) ha b
  · exact step Z lo t q ι z b grid g (D (.inr u)).lo (D (.inr u)).hi H 0
      (o' g (.inr u)) N r' s hκ ok.1 hn
      ((Nat.sub_le_sub_right (Nat.add_le_add_right ok.2 N) 1).trans hr) hs
      (D (.inr u)).pos (hheight z).1 energy R earlier (.inl (fun α => fromRaw (α,z.2) trivial b))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.issued1698
