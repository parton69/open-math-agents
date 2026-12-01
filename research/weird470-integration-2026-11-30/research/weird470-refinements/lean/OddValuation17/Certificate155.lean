import OddValuation17.Certificate154

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1240 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 3835 5040 127 3) chunk1239) D) D) D) D) D) D) (E (J 175 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 571 D) D)) D) D) (E (J 603 D) D)) D) D) D) D) (E (J 669 D) D)) (E (J 685 D) D)) D) D) (E (J 739 D) D)) D) (E (J 783 D) D)) (E (J 807 D) D)) D) (E (J 861 D) D)) D) D) D) D) D) (E (J 1103 D) D)) D) D) D) D) D) (E (J 1607 D) D)) (E (J 1749 D) D)) D) (E (J 2141 D) D)) (E (J 2421 D) D)) D) D) D) D) (E (J 7991 D) D)) (E (J 15683 D) D)) D)) D)) D) (E (J 187 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 659 D) D)) D) D) (E (J 699 D) D)) D) D) (E (J 747 D) D)) D) D) D) D) (E (J 853 D) D)) (E (J 879 D) D)) D) D) (E (J 971 D) D)) D) (E (J 1045 D) D)) (E (J 1089 D) D)) D) (E (J 1191 D) D)) D) D) D) D) D) (E (J 1709 D) D)) D) D) D) D) D) (E (J 3329 D) D)) (E (J 4005 D) D)) D) (E (J 6897 D) D)) (E (J 10987 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1240 : (State.search 3835 5040 109 3).Closed :=
  checkCertificate_sound cert_chunk1240 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1241 : Certificate := (P (P (P (S (State.search 3835 5040 109 3) chunk1240) (E (J 193 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 741 D) D)) D) D) (E (J 793 D) D)) D) D) (E (J 857 D) D)) D) D) D) D) (E (J 997 D) D)) (E (J 1033 D) D)) D) D) (E (J 1161 D) D)) D) (E (J 1273 D) D)) (E (J 1337 D) D)) D) (E (J 1495 D) D)) D) D) D) D) D) (E (J 2409 D) D)) D) D) D) D) D) (E (J 7663 D) D)) (E (J 12541 D) D)) D)) D)) D) (E (J 207 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 1011 D) D)) D) D) (E (J 1111 D) D)) D) D) (E (J 1239 D) D)) D) D) D) D) (E (J 1555 D) D)) (E (J 1643 D) D)) D) D) (E (J 1997 D) D)) D) (E (J 2345 D) D)) (E (J 2577 D) D)) D) (E (J 3233 D) D)) D) D) D) D) D) (E (J 18057 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1241 : (State.search 3835 5040 103 3).Closed :=
  checkCertificate_sound cert_chunk1241 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1242 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 3835 5040 103 3) chunk1241) (E (J 217 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 1133 D) D)) D) D) (E (J 1253 D) D)) D) D) (E (J 1409 D) D)) D) D) (E (J 1621 D) D)) D) D) D) D) (E (J 2211 D) D)) (E (J 2393 D) D)) D) D) (E (J 3221 D) D)) D) (E (J 4239 D) D)) (E (J 5063 D) D)) D) (E (J 8413 D) D)) D) D)) D)) D) (E (J 237 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 1977 D) D)) (E (J 2091 D) D)) D) D) (E (J 2539 D) D)) D) D) (E (J 3273 D) D)) D) D) (E (J 4699 D) D)) D) D) D) D) (E (J 20773 D) D)) (E (J 73739 D) D))) D)) D) D) D) (E (J 305 D) D)) D) D) (E (J 403 D) D)) D) (E (J 535 D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1242 : (State.search 3835 5040 77 3).Closed :=
  checkCertificate_sound cert_chunk1242 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1243 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D D) D) D) D)) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 325 D) D)) D) D) D) D) D) (E (J 355 D) D)) D) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 331 D) D)) D) D) D) D) D) (E (J 361 D) D)) D) D) D) D) D) (E (J 401 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 343 D) D)) D) D) D) D) D) (E (J 375 D) D)) D) D) D) D) D) (E (J 419 D) D)) (E (J 429 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 349 D) D)) D) D) D) D) D) (E (J 383 D) D)) D) D) D) D) D) (E (J 429 D) D)) (E (J 439 D) D)) D) (E (J 461 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1243 : (State.search 3445 4536 191 3).Closed :=
  checkCertificate_sound cert_chunk1243 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1244 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 3445 4536 191 3) chunk1243) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 371 D) D)) (E (J 377 D) D)) D) (E (J 387 D) D)) D) D) D) D) D) (E (J 431 D) D)) D) D) D) D) D) (E (J 491 D) D)) (E (J 503 D) D)) D) (E (J 531 D) D)) (E (J 547 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 379 D) D)) (E (J 385 D) D)) D) (E (J 397 D) D)) D) D) D) D) D) (E (J 441 D) D)) D) D) D) D) D) (E (J 505 D) D)) (E (J 519 D) D)) D) (E (J 549 D) D)) (E (J 565 D) D)) D) D) D) D) (E (J 675 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 397 D) D)) D) (E (J 409 D) D)) (E (J 415 D) D)) D) (E (J 431 D) D)) D) D) D) D) D) (E (J 483 D) D)) D) D) D) D) D) (E (J 559 D) D)) (E (J 577 D) D)) D) (E (J 613 D) D)) (E (J 635 D) D)) D) D) D) D) (E (J 777 D) D)) (E (J 815 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1244 : (State.search 3445 4536 173 3).Closed :=
  checkCertificate_sound cert_chunk1244 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1245 : Certificate := (P (P (P (P (P (S (State.search 3445 4536 173 3) chunk1244) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 433 D) D)) D) (E (J 447 D) D)) (E (J 455 D) D)) D) (E (J 473 D) D)) D) D) D) D) D) (E (J 537 D) D)) D) D) D) D) D) (E (J 633 D) D)) (E (J 655 D) D)) D) (E (J 703 D) D)) (E (J 731 D) D)) D) D) D) D) (E (J 925 D) D)) (E (J 981 D) D)) D) D) (E (J 1209 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 463 D) D)) D) (E (J 479 D) D)) (E (J 487 D) D)) D) (E (J 507 D) D)) D) D) D) D) D) (E (J 583 D) D)) D) D) D) D) D) (E (J 697 D) D)) (E (J 723 D) D)) D) (E (J 783 D) D)) (E (J 817 D) D)) D) D) D) D) (E (J 1069 D) D)) (E (J 1145 D) D)) D) D) (E (J 1469 D) D)) D) D) (E (J 2109 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1245 : (State.search 3445 4536 163 3).Closed :=
  checkCertificate_sound cert_chunk1245 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1246 : Certificate := (P (P (P (P (P (P (S (State.search 3445 4536 163 3) chunk1245) D) D) (E (J 159 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 483 D) D)) (E (J 491 D) D)) D) D) (E (J 519 D) D)) D) (E (J 539 D) D)) (E (J 551 D) D)) D) (E (J 575 D) D)) D) D) D) D) D) (E (J 673 D) D)) D) D) D) D) D) (E (J 833 D) D)) (E (J 871 D) D)) D) (E (J 959 D) D)) (E (J 1011 D) D)) D) D) D) D) (E (J 1425 D) D)) (E (J 1561 D) D)) D) D) (E (J 2235 D) D)) D) D) (E (J 4149 D) D)) D) (E (J 10529 D) D)) D)) D)) D) D) (E (J 167 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 549 D) D)) (E (J 559 D) D)) D) D) (E (J 595 D) D)) D) (E (J 623 D) D)) (E (J 639 D) D)) D) (E (J 673 D) D)) D) D) D) D) D) (E (J 811 D) D)) D) D) D) D) D) (E (J 1055 D) D)) (E (J 1115 D) D)) D) (E (J 1263 D) D)) (E (J 1355 D) D)) D) D) D) D) (E (J 2221 D) D)) (E (J 2573 D) D)) D) D) (E (J 5101 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1246 : (State.search 3445 4536 151 3).Closed :=
  checkCertificate_sound cert_chunk1246 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1247 : Certificate := (P (P (P (P (P (P (S (State.search 3445 4536 151 3) chunk1246) (E (J 169 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 577 D) D)) (E (J 589 D) D)) D) D) (E (J 629 D) D)) D) (E (J 659 D) D)) (E (J 677 D) D)) D) (E (J 715 D) D)) D) D) D) D) D) (E (J 875 D) D)) D) D) D) D) D) (E (J 1163 D) D)) (E (J 1237 D) D)) D) (E (J 1421 D) D)) (E (J 1539 D) D)) D) D) D) D) (E (J 2763 D) D)) (E (J 3329 D) D)) D) D) (E (J 9283 D) D)) D)) D)) D) D) D) D) (E (J 183 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 705 D) D)) D) D) D) D) (E (J 799 D) D)) (E (J 821 D) D)) D) D) (E (J 901 D) D)) D) (E (J 967 D) D)) (E (J 1003 D) D)) D) (E (J 1089 D) D)) D) D) D) D) D) (E (J 1507 D) D)) D) D) D) D) D) (E (J 2635 D) D)) (E (J 3043 D) D)) D) (E (J 4465 D) D)) (E (J 5883 D) D)) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1247 : (State.search 3445 4536 139 3).Closed :=
  checkCertificate_sound cert_chunk1247 _ (by decide +kernel)

end OddValuation17
