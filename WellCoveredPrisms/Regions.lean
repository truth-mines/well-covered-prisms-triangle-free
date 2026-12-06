module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import WellCoveredPrisms.ChallengeDefs

/-!
# Induced-Region Maximal Independent Sets and the Swap Certificate Lemma

Helper definitions (`MaxIndepIn`, `WellCoveredIn`) and the swap certificate lemma
(`not_wellCoveredIn_of_swap`) used to certify non-well-coveredness of induced subgraphs of the
prism `G □ K₂`.
-/

set_option autoImplicit false

@[expose] public section

namespace WellCoveredPrisms

section Regions

variable {W : Type*}

/-- `s` is a maximal independent set of the subgraph of `H` induced on `U`. -/
def MaxIndepIn (H : SimpleGraph W) (U s : Finset W) : Prop :=
  s ⊆ U ∧ (∀ a ∈ s, ∀ b ∈ s, ¬H.Adj a b) ∧ ∀ a ∈ U, a ∉ s → ∃ b ∈ s, H.Adj a b

/-- All maximal independent sets of the subgraph of `H` induced on `U` have the same size. -/
def WellCoveredIn (H : SimpleGraph W) (U : Finset W) : Prop :=
  ∀ s t, MaxIndepIn H U s → MaxIndepIn H U t → s.card = t.card

/-- An independent set inside `U` extends to a maximal independent set inside `U`. -/
theorem exists_maxIndepIn (H : SimpleGraph W) {U s₀ : Finset W} (hsub : s₀ ⊆ U)
    (hind : ∀ a ∈ s₀, ∀ b ∈ s₀, ¬H.Adj a b) : ∃ s, s₀ ⊆ s ∧ MaxIndepIn H U s := by
  classical
  obtain ⟨s, hs, hmax⟩ :=
    (U.powerset.filter fun t => s₀ ⊆ t ∧ ∀ c ∈ t, ∀ d ∈ t, ¬H.Adj c d).exists_max_image
      Finset.card
      ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, Finset.Subset.refl _, hind⟩⟩
  obtain ⟨hsU, hs₀, hsind⟩ := Finset.mem_filter.mp hs
  rw [Finset.mem_powerset] at hsU
  refine ⟨s, hs₀, hsU, hsind, fun a haU has => ?_⟩
  by_contra hno
  have hno' : ∀ b ∈ s, ¬H.Adj a b := fun b hb hab => hno ⟨b, hb, hab⟩
  have hmem : insert a s ∈
      U.powerset.filter fun t => s₀ ⊆ t ∧ ∀ c ∈ t, ∀ d ∈ t, ¬H.Adj c d := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
    · exact Finset.insert_subset haU hsU
    · exact fun x hx => Finset.mem_insert_of_mem (hs₀ hx)
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hx | hx <;> rcases Finset.mem_insert.mp hy with hy | hy
      · rw [hx, hy] at hxy
        exact H.irrefl hxy
      · rw [hx] at hxy
        exact hno' y hy hxy
      · rw [hy] at hxy
        exact hno' x hx hxy.symm
      · exact hsind x hx y hy hxy
  have hle := hmax _ hmem
  rw [Finset.card_insert_of_notMem has] at hle
  omega


/-- Lemma 2 (swap). -/
theorem not_wellCoveredIn_of_swap {H : SimpleGraph W} {U B : Finset W} {p q₁ q₂ : W}
    (hBU : B ⊆ U) (hB : ∀ a ∈ B, ∀ b ∈ B, ¬H.Adj a b) (hp : p ∈ B)
    (hq₁U : q₁ ∈ U) (hq₂U : q₂ ∈ U) (hq : q₁ ≠ q₂) (hqq : ¬H.Adj q₁ q₂)
    (hpq₁ : H.Adj p q₁) (hpq₂ : H.Adj p q₂)
    (hcov₁ : ∀ n ∈ U, H.Adj q₁ n → n = p ∨ ∃ b ∈ B, H.Adj n b)
    (hcov₂ : ∀ n ∈ U, H.Adj q₂ n → n = p ∨ ∃ b ∈ B, H.Adj n b) : ¬WellCoveredIn H U := by
  classical
  intro hwc
  obtain ⟨O, hBO, hOU, hOind, hOmax⟩ := exists_maxIndepIn H hBU hB
  have hpO : p ∈ O := hBO hp
  have hq₁O : q₁ ∉ O := fun h => hOind p hpO q₁ h hpq₁
  have hq₂O : q₂ ∉ O := fun h => hOind p hpO q₂ h hpq₂
  have key : ∀ q, (∀ n ∈ U, H.Adj q n → n = p ∨ ∃ b ∈ B, H.Adj n b) →
      ∀ x ∈ O.erase p, ¬H.Adj q x := by
    intro q hcov x hx hadj
    have hxO := Finset.mem_of_mem_erase hx
    rcases hcov x (hOU hxO) hadj with h | ⟨b, hb, hxb⟩
    · exact Finset.ne_of_mem_erase hx h
    · exact hOind x hxO b (hBO hb) hxb
  have hq₂E : q₂ ∉ O.erase p := fun h => hq₂O (Finset.mem_of_mem_erase h)
  have hq₁I : q₁ ∉ insert q₂ (O.erase p) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hq h
    · exact hq₁O (Finset.mem_of_mem_erase h)
  have hsub : insert q₁ (insert q₂ (O.erase p)) ⊆ U := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | hx
    · rw [h]
      exact hq₁U
    rcases Finset.mem_insert.mp hx with h | hx
    · rw [h]
      exact hq₂U
    · exact hOU (Finset.mem_of_mem_erase hx)
  have hind : ∀ a ∈ insert q₁ (insert q₂ (O.erase p)),
      ∀ b ∈ insert q₁ (insert q₂ (O.erase p)), ¬H.Adj a b := by
    intro a ha b hb hab
    rw [Finset.mem_insert, Finset.mem_insert] at ha hb
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
    · rw [ha, hb] at hab
      exact H.irrefl hab
    · rw [ha, hb] at hab
      exact hqq hab
    · rw [ha] at hab
      exact key q₁ hcov₁ b hb hab
    · rw [ha, hb] at hab
      exact hqq hab.symm
    · rw [ha, hb] at hab
      exact H.irrefl hab
    · rw [ha] at hab
      exact key q₂ hcov₂ b hb hab
    · rw [hb] at hab
      exact key q₁ hcov₁ a ha hab.symm
    · rw [hb] at hab
      exact key q₂ hcov₂ a ha hab.symm
    · exact hOind a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
  obtain ⟨O', hO₀O', hO'⟩ := exists_maxIndepIn H hsub hind
  have h1 := hwc O O' ⟨hOU, hOind, hOmax⟩ hO'
  have h2 := Finset.card_le_card hO₀O'
  rw [Finset.card_insert_of_notMem hq₁I, Finset.card_insert_of_notMem hq₂E,
    Finset.card_erase_of_mem hpO] at h2
  have h3 : 0 < O.card := Finset.card_pos.mpr ⟨p, hpO⟩
  omega

/-- For the region of all vertices, `MaxIndepIn` is maximality among independent sets in the
sense of Mathlib. -/
theorem maxIndepIn_univ_iff [Fintype W] {H : SimpleGraph W} {s : Finset W} :
    MaxIndepIn H Finset.univ s ↔ Maximal (fun u : Finset W => H.IsIndepSet (u : Set W)) s := by
  classical
  constructor
  · rintro ⟨-, hind, hmax⟩
    refine ⟨fun a ha b hb _ => hind a ha b hb, fun t ht hst a hat => ?_⟩
    by_contra has
    obtain ⟨b, hb, hab⟩ := hmax a (Finset.mem_univ a) has
    exact ht hat (hst hb) (H.ne_of_adj hab) hab
  · rintro ⟨hind, hmax⟩
    refine ⟨Finset.subset_univ s, fun a ha b hb hab => hind ha hb (H.ne_of_adj hab) hab,
      fun a _ has => ?_⟩
    by_contra hno
    have hins : H.IsIndepSet ((insert a s : Finset W) : Set W) := by
      intro x hx y hy hxy hadj
      rw [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hxy (hx.trans hy.symm)
      · rw [hx] at hadj
        exact hno ⟨y, hy, hadj⟩
      · rw [hy] at hadj
        exact hno ⟨x, hx, hadj.symm⟩
      · exact hind hx hy hxy hadj
    exact has (hmax hins (Finset.subset_insert a s) (Finset.mem_insert_self a s))

end Regions

theorem wellCoveredIn_univ_iff {W : Type*} [Fintype W] {H : SimpleGraph W} :
    WellCoveredIn H Finset.univ ↔ IsWellCovered H :=
  ⟨fun h s t hs ht => h s t (maxIndepIn_univ_iff.mpr hs) (maxIndepIn_univ_iff.mpr ht),
    fun h s t hs ht => h s t (maxIndepIn_univ_iff.mp hs) (maxIndepIn_univ_iff.mp ht)⟩

end WellCoveredPrisms
