import OddValuation17.Certificate032

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk264 : Certificate := (E (J 155 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 4565 6048 197 2) chunk263) D) (E (J 829 D) (E (J 849 D) D))) (E (J 869 D) (E (J 889 D) D))) D) D) D) D) (E (J 1157 D) (E (J 1201 D) D))) (E (J 1247 D) (E (J 1297 D) D))) D) D) (E (J 1641 D) (E (J 1735 D) D))) D) D) (E (J 2483 D) (E (J 2723 D) D))) D) (E (J 3895 D) (E (J 4559 D) D))) D) D) (E (J 42145 D) D))) (E (J 159 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 393 D) D)) (E (J 397 D) D)) D) D) (E (J 411 D) D)) D) D) (E (J 425 D) D)) D) D) (E (J 443 D) D)) D) D) D) D) (E (J 479 D) D)) (E (J 487 D) D)) D) D) (E (J 513 D) D)) D) (E (J 533 D) D)) (E (J 545 D) D)) D) (E (J 569 D) D)) D) D) D) D) D) (E (J 665 D) D)) D) D) D) D) D) (E (J 821 D) D)) (E (J 857 D) D)) D) (E (J 941 D) D)) (E (J 991 D) D)) D) D) D) D) (E (J 1389 D) D)) (E (J 1519 D) D)) D) D) (E (J 2147 D) D)) D) D) (E (J 3855 D) D)) D) (E (J 8825 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk264 : (State.power 55 72 83 1 2).Closed :=
  checkCertificate_sound cert_chunk264 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk265 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 355 D) D)) D) D) (E (J 363 D) D)) D) D) D) D) D) D) (E (J 381 D) D)) D) (E (J 387 D) D)) (E (J 391 D) D)) D) (E (J 397 D) D)) D) D) D) D) D) D) (E (J 423 D) D)) D) D) D) D) (E (J 445 D) D)) (E (J 451 D) D)) D) (E (J 461 D) D)) D) D) (E (J 479 D) D)) (E (J 485 D) D)) D) D) (E (J 505 D) D)) D) D) (E (J 529 D) D)) D) D) (E (J 557 D) D)) D) D) D) D) (E (J 613 D) D)) (E (J 627 D) D)) D) D) (E (J 671 D) D)) D) (E (J 707 D) D)) (E (J 727 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk265 : (State.search 4345 5760 227 2).Closed :=
  checkCertificate_sound cert_chunk265 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk266 : Certificate := (E (J 171 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 4345 5760 227 2) chunk265) D) (E (J 771 D) D)) D) D) D) D) D) (E (J 959 D) D)) D) D) D) D) D) (E (J 1319 D) (E (J 1365 D) D))) (E (J 1413 D) (E (J 1467 D) D))) D) (E (J 1659 D) (E (J 1737 D) D))) (E (J 1823 D) (E (J 1919 D) D))) D) D) D) D) (E (J 3835 D) (E (J 4341 D) D))) (E (J 5017 D) (E (J 5941 D) D))) D) D) (E (J 150161 D) D))) (E (J 177 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 485 D) D)) D) (E (J 497 D) D)) D) D) (E (J 517 D) D)) (E (J 525 D) D)) D) D) (E (J 549 D) D)) D) D) (E (J 577 D) D)) D) D) (E (J 611 D) D)) D) D) D) D) (E (J 679 D) D)) (E (J 695 D) D)) D) D) (E (J 751 D) D)) D) (E (J 797 D) D)) (E (J 821 D) D)) D) (E (J 879 D) D)) D) D) D) D) D) (E (J 1131 D) D)) D) D) D) D) D) (E (J 1667 D) D)) (E (J 1821 D) D)) D) (E (J 2251 D) D)) (E (J 2563 D) D)) D) D) D) D) (E (J 9757 D) D)) (E (J 24329 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk266 : (State.power 55 72 79 1 2).Closed :=
  checkCertificate_sound cert_chunk266 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk267 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 423 D) D)) D) D) D) D) (E (J 433 (P D D)) D)) D) D) D) (E (J 443 D) D)) D) (E (J 449 D) D)) D) D) D) (E (J 459 D) D)) D) D) (E (J 467 D) D)) D) (E (J 473 D) D)) D) D) (E (J 483 D) D)) D) D) (E (J 493 D) D)) D) D) D) (E (J 509 D) D)) D) D) (E (J 521 D) D)) D) (E (J 531 D) D)) (E (J 535 D) D)) D) D) D) D) (E (J 561 D) D)) D) D) (E (J 579 D) D)) D) D) D) D) D) D) (E (J 627 D) D)) D) (E (J 643 D) D)) (E (J 651 D) D)) D) (E (J 669 D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk267 : (State.search 4015 5328 305 2).Closed :=
  checkCertificate_sound cert_chunk267 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk268 : Certificate := (E (J 209 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 4015 5328 305 2) chunk267) D) D) D) D) D) (E (J 747 D) D)) D) D) D) D) (E (J 821 D) D)) (E (J 839 D) D)) D) (E (J 877 D) D)) D) D) (E (J 943 D) D)) (E (J 967 D) D)) D) D) (E (J 1053 D) D)) D) D) (E (J 1163 D) D)) D) D) (E (J 1303 D) D)) D) D) D) D) (E (J 1659 D) D)) (E (J 1759 D) D)) D) D) (E (J 2169 D) D)) D) (E (J 2589 D) D)) (E (J 2875 D) D)) D) (E (J 3715 D) D)) D) D) D) D) D) (E (J 65133 D) D))) (E (J 217 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 869 D) D)) D) D) D) D) (E (J 969 D) D)) (E (J 993 D) D)) D) (E (J 1047 D) D)) D) D) (E (J 1143 D) D)) (E (J 1179 D) D)) D) D) (E (J 1309 D) D)) D) D) (E (J 1481 D) D)) D) D) (E (J 1717 D) D)) D) D) D) D) (E (J 2395 D) D)) (E (J 2611 D) D)) D) D) (E (J 3627 D) D)) D) (E (J 4973 D) D)) (E (J 6143 D) D)) D) (E (J 11889 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk268 : (State.power 55 72 73 1 2).Closed :=
  checkCertificate_sound cert_chunk268 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk269 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 459 D) D)) D) D) D) (E (J 467 D) D)) D) D) (E (J 473 D) D)) D) (E (J 479 D) D)) D) D) (E (J 485 D) D)) (E (J 489 D) D)) D) D) D) D) (E (J 501 D) D)) (E (J 505 D) D)) D) D) D) D) (E (J 521 D) D)) D) D) D) (E (J 533 D) D)) D) (E (J 541 D) D)) D) D) D) (E (J 557 D) D)) D) D) (E (J 569 D) D)) D) (E (J 579 D) D)) D) D) (E (J 593 D) D)) D) D) (E (J 609 D) D)) D) D) D) (E (J 631 D) D)) D) D) (E (J 651 D) D)) D) (E (J 665 D) D)) (E (J 673 D) D)) D) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk269 : (State.search 3905 5184 339 2).Closed :=
  checkCertificate_sound cert_chunk269 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk270 : Certificate := (E (J 227 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 3905 5184 339 2) chunk269) (E (J 713 D) D)) D) D) (E (J 743 D) D)) D) D) D) D) D) D) (E (J 823 D) D)) D) (E (J 851 D) D)) (E (J 867 D) D)) D) (E (J 899 D) D)) D) D) D) D) D) D) (E (J 1045 D) D)) D) D) D) D) (E (J 1197 D) D)) (E (J 1233 D) D)) D) (E (J 1317 D) D)) D) D) (E (J 1471 D) D)) (E (J 1533 D) D)) D) D) (E (J 1761 D) D)) D) D) (E (J 2085 D) D)) D) D) (E (J 2585 D) D)) D) D) D) D) (E (J 4501 D) D)) (E (J 5331 D) D)) D) D) (E (J 12461 D) D)) D) (E (J 178601 D) D))) (E (J 239 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 1315 D) D)) D) D) D) D) (E (J 1563 D) D)) (E (J 1625 D) D)) D) (E (J 1773 D) D)) D) D) (E (J 2065 D) D)) (E (J 2189 D) D)) D) D) (E (J 2685 D) D)) D) D) (E (J 3523 D) D)) D) D) (E (J 5231 D) D)) D) D) D) D) (E (J 37717 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk270 : (State.power 55 72 71 1 2).Closed :=
  checkCertificate_sound cert_chunk270 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk271 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 567 D) D)) D) D) (E (J 575 D) D)) D) D) D) D) (E (J 585 D) D)) D) D) (E (J 593 D) D)) D) D) D) D) D) D) D) D) (E (J 615 D) D)) (E (J 619 D) D)) D) D) D) D) D) (E (J 635 D) D)) D) D) (E (J 645 D) D)) D) (E (J 653 D) D)) D) D) D) (E (J 667 D) D)) D) (E (J 673 D) D)) D) D) D) (E (J 689 D) D)) D) D) D) D) D) (E (J 717 D) D)) D) (E (J 725 D) D)) (E (J 731 D) D)) D) (E (J 741 D) D)) D) D) D) (E (J 763 D) D)) D) D) (E (J 781 D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk271 : (State.search 3685 4896 441 2).Closed :=
  checkCertificate_sound cert_chunk271 _ (by decide +kernel)

end OddValuation17
