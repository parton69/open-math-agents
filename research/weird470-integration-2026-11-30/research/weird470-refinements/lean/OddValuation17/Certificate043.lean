import OddValuation17.Certificate042

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk344 : Certificate := (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) D) D) D) D) (E (J 165 D) D)) (E (J 169 D) D)) D) D) (E (J 179 D) D)) D) (E (J 187 D) D)) D) D) D) D) D) D) (E (J 227 D) (E (J 231 D) D))) D) (E (J 245 D) (E (J 251 D) D))) (E (J 255 D) (E (J 261 D) D))) D) (E (J 281 D) (E (J 289 D) D))) (E (J 297 D) (E (J 307 D) D))) D) (E (J 339 D) (E (J 351 D) D))) D) D) D) (E (J 491 D) (E (J 525 D) D))) D) D) (E (J 813 D) (E (J 921 D) D))) D) (E (J 1599 D) (E (J 2141 D) D))) D)) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 157 D) D)) (E (J 159 D) D)) D) D) D) D) (E (J 173 D) D)) (E (J 177 D) D)) D) D) (E (J 187 D) D)) D) (E (J 197 D) D)) D) D) D) D) D) D) (E (J 243 D) D)) D) (E (J 263 D) D)) (E (J 275 D) D)) D) (E (J 307 D) D)) (E (J 325 D) D)) D) (E (J 375 D) D)) D) D) D) (E (J 571 D) D)) D) D) (E (J 1057 D) D)) D) (E (J 2917 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk344 : (State.power 575 744 59 1 2).Closed :=
  checkCertificate_sound cert_chunk344 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk345 : Certificate := (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 179 D) D)) D) D) (E (J 187 D) D)) D) (E (J 191 D) D)) D) D) (E (J 201 D) D)) D) D) (E (J 211 D) D)) (E (J 215 D) D)) D) D) D) D) (E (J 241 D) D)) (E (J 247 D) D)) D) D) (E (J 269 D) D)) D) (E (J 287 D) D)) D) D) D) D) D) D) (E (J 399 D) (E (J 411 D) D))) D) (E (J 457 D) (E (J 475 D) D))) (E (J 495 D) (E (J 517 D) D))) D) (E (J 603 D) (E (J 639 D) D))) (E (J 681 D) (E (J 729 D) D))) D) (E (J 941 D) (E (J 1045 D) D))) D) D) D) (E (J 6865 D) (E (J 48039 D) D)))) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 199 D) D)) D) (E (J 205 D) D)) D) D) (E (J 215 D) D)) D) D) (E (J 229 D) D)) (E (J 233 D) D)) D) D) D) D) (E (J 263 D) D)) (E (J 269 D) D)) D) D) (E (J 297 D) D)) D) (E (J 319 D) D)) D) D) D) D) D) D) (E (J 463 D) D)) D) (E (J 543 D) D)) (E (J 599 D) D)) D) (E (J 765 D) D)) (E (J 895 D) D)) D) (E (J 1401 D) D)) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk345 : (State.power 575 744 53 1 2).Closed :=
  checkCertificate_sound cert_chunk345 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk346 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 575 744 83 3) chunk339) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) (E (J 117 D) D))) D) (E (J 119 D) (E (J 121 D) D))) (E (J 123 D) (E (J 123 D) D))) D) (E (J 129 D) (E (J 129 D) D))) (E (J 131 D) (E (J 133 D) D))) D) (E (J 139 D) (E (J 141 D) D))) D) D) D) (E (J 159 D) (E (J 163 D) D))) D) D) (E (J 183 D) (E (J 187 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) D) (E (J 123 D) D)) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 141 D) D)) D) D) D) (E (J 163 D) D)) D) D) (E (J 189 D) D)) D) D))) D) D) (S (State.power 575 744 73 1 2) chunk340)) (S (State.power 575 744 71 1 2) chunk341)) D) (S (State.power 575 744 67 1 2) chunk342)) D) D) (S (State.power 575 744 61 1 2) chunk343)) (S (State.power 575 744 59 1 2) chunk344)) D) D) (S (State.power 575 744 53 1 2) chunk345)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk346 : (State.search 575 744 49 3).Closed :=
  checkCertificate_sound cert_chunk346 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk347 : Certificate := (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 235 D) D)) D) D) D) D) D) (E (J 253 D) D)) (E (J 257 D) D)) D) (E (J 263 D) D)) (E (J 267 D) D)) D) D) D) D) (E (J 289 D) D)) (E (J 295 D) D)) D) D) (E (J 313 D) D)) D) D) (E (J 335 D) D)) D) (E (J 351 D) D)) D) D) (E (J 383 D) D)) D) D) (E (J 423 D) D)) (E (J 441 D) D)) D) D) D) D) (E (J 559 D) D)) (E (J 593 D) D)) D) D) (E (J 739 D) D)) D) (E (J 897 D) (E (J 949 D) D))) D) D) D) D) D) D) (E (J 6801 D) (E (J 14405 D) D)))) (E (J 115 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 333 D) D)) (E (J 339 D) D)) D) D) (E (J 363 D) D)) D) D) (E (J 393 D) D)) D) (E (J 417 D) D)) D) D) (E (J 461 D) D)) D) D) (E (J 523 D) D)) (E (J 547 D) D)) D) D) D) D) (E (J 743 D) D)) (E (J 805 D) D)) D) D) (E (J 1099 D) D)) D) (E (J 1489 D) D)) D) D) D) D) D)) (E (J 117 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk347 : (State.power 575 744 47 1 2).Closed :=
  checkCertificate_sound cert_chunk347 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk348 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 285 D) D)) (E (J 287 D) D)) D) (E (J 293 D) D)) D) D) (E (J 299 D) D)) (E (J 301 D) D)) D) D) (E (J 309 D) D)) D) D) (E (J 319 D) D)) D) D) (E (J 327 D) D)) D) D) D) D) (E (J 347 D) D)) (E (J 351 D) D)) D) D) (E (J 365 D) D)) D) (E (J 375 D) D)) (E (J 381 D) D)) D) (E (J 393 D) D)) D) D) D) D) D) (E (J 435 D) D)) D) D) D) D) D) (E (J 497 D) D)) (E (J 511 D) D)) D) (E (J 539 D) D)) (E (J 555 D) D)) D) D) D) D) (E (J 661 D) D)) (E (J 689 D) D)) D) D) (E (J 795 D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk348 : (State.search 24725 32736 171 2).Closed :=
  checkCertificate_sound cert_chunk348 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk349 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 339 D) D)) D) D) (E (J 345 D) D)) D) D) D) D) D) D) (E (J 361 D) D)) D) (E (J 367 D) D)) (E (J 369 D) D)) D) (E (J 375 D) D)) D) D) D) D) D) D) (E (J 399 D) D)) D) D) D) D) (E (J 419 D) D)) (E (J 423 D) D)) D) (E (J 433 D) D)) D) D) (E (J 447 D) D)) (E (J 453 D) D)) D) D) (E (J 471 D) D)) D) D) (E (J 493 D) D)) D) D) (E (J 515 D) D)) D) D) D) D) (E (J 563 D) D)) (E (J 575 D) D)) D) D) (E (J 613 D) D)) D) (E (J 643 D) D)) (E (J 659 D) D)) D) (E (J 695 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk349 : (State.search 23575 31248 223 2).Closed :=
  checkCertificate_sound cert_chunk349 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk350 : Certificate := (P (P (P (P (S (State.search 575 744 49 3) chunk346) (S (State.power 575 744 47 1 2) chunk347)) D) (E (J 141 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 24725 32736 171 2) chunk348) D) (E (J 951 D) D)) D) (E (J 1105 D) D)) D) D) (E (J 1487 D) D)) D) D) (E (J 2375 D) D)) (E (J 3007 D) D)) D) D) D)) (E (J 153 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 787 D) D)) D) D) D) D) (E (J 1017 D) D)) (E (J 1083 D) D)) D) D) (E (J 1371 D) D)) D) D) (E (J 1911 D) D)) D) (E (J 2653 D) D)) D) D) (E (J 6947 D) D)) D)) (E (J 153 D) D)))) (E (J 167 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 23575 31248 223 2) chunk349) D) D) D) D) D) (E (J 843 D) D)) D) D) D) D) D) (E (J 1109 D) D)) (E (J 1175 D) D)) D) (E (J 1341 D) D)) (E (J 1445 D) D)) D) D) D) D) (E (J 2475 D) D)) (E (J 2919 D) D)) D) D) (E (J 6673 D) D)) D) D)) (E (J 187 (P (P (P (P (P D (E (J 3707 D) D)) D) (E (J 6059 D) D)) (E (J 9005 D) D)) D)) (E (J 187 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk350 : (State.search 575 744 41 3).Closed :=
  checkCertificate_sound cert_chunk350 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk351 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 603 D) D)) D) D) (E (J 609 D) D)) D) D) D) D) (E (J 621 D) D)) D) D) (E (J 627 D) D)) (E (J 629 D) D)) D) D) (E (J 637 D) D)) D) D) (E (J 645 D) D)) D) D) D) D) (E (J 659 D) D)) D) D) (E (J 667 D) D)) D) D) D) D) D) D) D) D) (E (J 697 D) D)) (E (J 701 D) D)) D) D) D) D) D) (E (J 725 D) D)) D) D) (E (J 737 D) D)) D) (E (J 745 D) D)) D) D) D) (E (J 763 D) D)) D) (E (J 773 D) D)) D) D) D) (E (J 795 D) D)) D) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk351 : (State.search 21275 28272 471 2).Closed :=
  checkCertificate_sound cert_chunk351 _ (by decide +kernel)

end OddValuation17
