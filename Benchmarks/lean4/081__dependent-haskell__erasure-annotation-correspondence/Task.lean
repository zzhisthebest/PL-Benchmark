import Language

namespace DependentHaskell
open relflag tm brs co constraint sort sig_sort

theorem erase_mutual :
  (∀ G a A, AnnTyping G a A →
          Typing (erase_context G) (erase_tm a) (erase_tm A)) ∧
  (∀ G phi, AnnPropWff G phi →
          PropWff (erase_context G) (erase_constraint phi)) ∧
  (∀ G D g p1 p2, AnnIso G D g p1 p2 →
          Iso (erase_context G) D
              (erase_constraint p1) (erase_constraint p2)) ∧
  (∀ G D g a b,
      AnnDefEq G D g a b →
      ∀ A, AnnTyping G a A →
             DefEq (erase_context G) D (erase_tm a) (erase_tm b) (erase_tm A)) ∧
  (∀ G, AnnCtx G → Ctx (erase_context G) ∧
    ∀ c t, binds c t G → binds c (erase_sort t) (erase_context G)) := by sorry

theorem annotation_mutual :
  (∀ G a A, Typing G a A →
     ∀ G0, erase_context G0 = G → AnnCtx G0 →
     ∃ a0 A0,
         (erase_tm a0) = a ∧
         (erase_tm A0) = A ∧
         AnnTyping G0 a0 A0) ∧
  (∀ G phi, PropWff G phi →
     ∀ G0, erase_context G0 = G → AnnCtx G0 →
     ∃ phi0,
          erase_constraint phi0 = phi ∧
          AnnPropWff G0 phi0) ∧
  (∀ G D p1 p2, Iso G D p1 p2 →
     ∀ G0, erase_context G0 = G → AnnCtx G0 →
     ∃ g0 p1' p2',
       (erase_constraint p1') = p1 ∧
       (erase_constraint p2') = p2 ∧
       AnnIso G0 D g0 p1' p2') ∧
  (∀ G D a b A, DefEq G D a b A →
     ∀ G0, erase_context G0 = G → AnnCtx G0 →
     ∃ g a0 b0 A0,
       (erase_tm a0) = a ∧
       (erase_tm b0) = b ∧
       (erase_tm A0) = A ∧
       AnnDefEq G0 D g a0 b0 ∧ AnnTyping G0 a0 A0 ∧ AnnTyping G0 b0 A0) ∧
  (∀ G, Ctx G → True) := by sorry

end DependentHaskell
