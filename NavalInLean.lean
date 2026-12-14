module

public import NavalInLean.Core
public import NavalInLean.Intro
public import NavalInLean.Ch01
public import NavalInLean.Ch02
public import NavalInLean.Ch03
public import NavalInLean.Ch04
public import NavalInLean.Ch05
public import NavalInLean.Ch06
public import NavalInLean.Ch07
public import NavalInLean.Ch08
public import NavalInLean.Ch09
public import NavalInLean.Across

public section

namespace NavalInLean

def allClaims : List Claim :=
  Intro.claims ++
  Ch01.claims ++
  Ch02.claims ++
  Ch03.claims ++
  Ch04.claims ++
  Ch05.claims ++
  Ch06.claims ++
  Ch07.claims ++
  Ch08.claims ++
  Ch09.claims ++
  Across.claims

end NavalInLean
