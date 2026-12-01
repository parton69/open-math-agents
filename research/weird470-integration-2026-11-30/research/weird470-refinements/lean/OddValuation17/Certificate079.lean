import OddValuation17.Certificate078

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk632 : Certificate := (P (P (P (S (State.search 1729 2240 71 3) chunk631) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 147 D) D)) (E (J 149 D) D)) D) D) (E (J 157 D) D)) D) (E (J 163 D) D)) D) D) D) D) D) D) (E (J 195 D) D)) D) (E (J 207 D) D)) (E (J 215 D) D)) D) (E (J 233 D) D)) (E (J 245 D) D)) D) (E (J 271 D) D)) D) D) D) (E (J 361 D) (E (J 379 D) D))) D) D) (E (J 511 D) (E (J 551 D) D))) D) (E (J 737 D) (E (J 835 D) D))) D) D) (E (J 3041 D) (E (J 6965 D) D)))) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 289 D) D)) D) D) D) (E (J 393 D) D)) D) D) (E (J 575 D) D)) D) (E (J 879 D) D)) D) D) (E (J 9155 D) D))) D))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk632 : (State.search 1729 2240 65 3).Closed :=
  checkCertificate_sound cert_chunk632 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk633 : Certificate := (P (P (S (State.search 1729 2240 65 3) chunk632) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 163 D) D)) D) D) (E (J 169 D) D)) (E (J 171 D) D)) D) D) D) D) (E (J 187 D) D)) (E (J 191 D) D)) D) D) (E (J 205 D) D)) D) (E (J 215 D) D)) D) D) D) D) D) D) (E (J 271 D) D)) D) (E (J 297 D) D)) (E (J 313 D) D)) D) (E (J 353 D) D)) (E (J 379 D) D)) D) (E (J 447 D) D)) D) D) D) (E (J 759 D) (E (J 839 D) D))) D) D) (E (J 1949 D) (E (J 2707 D) D))) D)) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 389 D) D)) (E (J 421 D) D)) D) (E (J 507 D) D)) D) D) D) (E (J 951 D) D)) D) D) (E (J 4027 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk633 : (State.search 1729 2240 61 3).Closed :=
  checkCertificate_sound cert_chunk633 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk634 : Certificate := (P (P (P (S (State.search 1729 2240 61 3) chunk633) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 171 D) D)) D) D) (E (J 179 D) D)) D) D) (E (J 187 D) D)) (E (J 189 D) D)) D) D) D) D) (E (J 209 D) D)) (E (J 213 D) D)) D) D) (E (J 231 D) D)) D) (E (J 243 D) D)) D) D) D) D) D) D) (E (J 319 D) D)) D) (E (J 355 D) D)) (E (J 379 D) D)) D) (E (J 439 D) D)) (E (J 477 D) D)) D) (E (J 593 D) D)) D) D) D) (E (J 1299 D) (E (J 1551 D) D))) D) D)) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P D (E (J 423 D) D)) D) (E (J 501 D) D)) (E (J 553 D) D)) D) (E (J 713 D) D)) D) D) D) (E (J 2055 D) D)) D)) D))) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk634 : (State.search 1729 2240 55 3).Closed :=
  checkCertificate_sound cert_chunk634 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk635 : Certificate := (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 199 D) D)) D) (E (J 205 D) D)) (E (J 207 D) D)) D) D) D) D) (E (J 219 D) D)) (E (J 223 D) D)) D) D) (E (J 233 D) D)) D) D) (E (J 245 D) D)) D) (E (J 253 D) D)) D) D) (E (J 269 D) D)) D) D) (E (J 289 D) D)) (E (J 297 D) D)) D) D) D) D) (E (J 345 D) D)) (E (J 359 D) D)) D) D) (E (J 407 D) D)) D) (E (J 451 D) D)) D) D) D) D) D) D) (E (J 801 D) D)) D) (E (J 1081 D) D)) (E (J 1325 D) D)) D) (E (J 2529 D) D)) (E (J 4877 D) D)) D)) (E (J 101 (P (P (P (P (P (P (P D D) (E (J 1113 D) D)) D) (E (J 1737 D) D)) (E (J 2465 D) D)) D) (E (J 21723 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk635 : (State.power 1729 2240 53 1 2).Closed :=
  checkCertificate_sound cert_chunk635 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk636 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 261 D) D)) D) D) (E (J 269 D) D)) D) D) D) D) (E (J 281 D) D)) (E (J 283 D) D)) D) D) (E (J 293 D) D)) D) (E (J 299 D) D)) (E (J 303 D) D)) D) (E (J 309 D) D)) D) D) D) D) D) (E (J 337 D) D)) D) D) D) D) D) (E (J 373 D) D)) (E (J 379 D) D)) D) (E (J 395 D) D)) (E (J 403 D) D)) D) D) D) D) (E (J 457 D) D)) (E (J 471 D) D)) D) D) (E (J 517 D) D)) D) D) (E (J 579 D) D)) D) (E (J 633 D) D)) D) D) (E (J 743 D) D)) D) D) (E (J 913 D) D)) (E (J 993 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk636 : (State.search 81263 107520 145 2).Closed :=
  checkCertificate_sound cert_chunk636 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk637 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 357 D) D)) D) D) (E (J 365 D) D)) D) D) D) D) D) D) (E (J 383 D) D)) D) (E (J 389 D) D)) (E (J 391 D) D)) D) (E (J 399 D) D)) D) D) D) D) D) D) (E (J 425 D) D)) D) D) D) D) (E (J 447 D) D)) (E (J 453 D) D)) D) (E (J 463 D) D)) D) D) (E (J 481 D) D)) (E (J 487 D) D)) D) D) (E (J 509 D) D)) D) D) (E (J 533 D) D)) D) D) (E (J 561 D) D)) D) D) D) D) (E (J 617 D) D)) (E (J 631 D) D)) D) D) (E (J 677 D) D)) D) (E (J 713 D) D)) (E (J 733 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk637 : (State.search 74347 98560 227 2).Closed :=
  checkCertificate_sound cert_chunk637 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk638 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 439 D) D)) (E (J 441 D) D)) D) D) D) D) (E (J 453 D) D)) D) D) D) (E (J 463 D) D)) D) (E (J 467 D) D)) D) D) D) (E (J 479 D) D)) D) D) (E (J 489 D) D)) D) (E (J 495 D) D)) D) D) (E (J 505 D) D)) D) D) (E (J 517 D) D)) D) D) D) (E (J 535 D) D)) D) D) (E (J 549 D) D)) D) (E (J 557 D) D)) (E (J 563 D) D)) D) D) D) D) (E (J 591 D) D)) D) D) (E (J 611 D) D)) D) D) D) D) D) D) (E (J 665 D) D)) D) (E (J 683 D) D)) (E (J 693 D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk638 : (State.search 70889 94080 309 2).Closed :=
  checkCertificate_sound cert_chunk638 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk639 : Certificate := (P (P (P (P (P (P (P (S (State.search 1729 2240 55 3) chunk634) (S (State.power 1729 2240 53 1 2) chunk635)) D) D) (E (J 129 (P (P (P (P (P (P (P (S (State.search 81263 107520 145 2) chunk636) D) D) (E (J 1895 D) D)) (E (J 2363 D) D)) D) D) (E (J 10939 D) D))) (E (J 137 D) D))) D) (E (J 173 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 74347 98560 227 2) chunk637) D) (E (J 777 D) D)) D) D) D) D) D) (E (J 969 D) D)) D) D) D) D) D) (E (J 1337 D) D)) (E (J 1435 D) D)) D) (E (J 1689 D) D)) (E (J 1859 D) D)) D) D) D) D) (E (J 3995 D) D)) (E (J 5295 D) D)) D) D)) (E (J 189 D) D))) (E (J 213 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 70889 94080 309 2) chunk638) (E (J 713 D) D)) D) D) D) D) D) D) (E (J 803 D) D)) D) D) D) D) (E (J 889 D) D)) (E (J 909 D) D)) D) (E (J 953 D) D)) D) D) (E (J 1031 D) D)) (E (J 1061 D) D)) D) D) (E (J 1167 D) D)) D) D) (E (J 1301 D) D)) D) D) (E (J 1479 D) D)) D) D) D) D) (E (J 1957 D) D)) (E (J 2099 D) D)) D) D) (E (J 2709 D) D)) D) (E (J 3395 D) D)) (E (J 3901 D) D)) D) (E (J 5631 D) D)) D) D) D) D)) (E (J 245 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk639 : (State.search 1729 2240 41 3).Closed :=
  checkCertificate_sound cert_chunk639 _ (by decide +kernel)

end OddValuation17
