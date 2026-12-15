import Language

namespace DependentHaskell
open relflag tm brs co constraint sort sig_sort

def FC_typechecker (t : tm) : Sum { T : tm // AnnTyping [] t T } (PLift (∀ T, ¬ AnnTyping [] t T)) := by sorry

end DependentHaskell
