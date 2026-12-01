import OddValuation17.Certificate045

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk368 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 277 D) D)) (E (J 279 D) D)) D) D) (E (J 285 D) D)) D) D) (E (J 293 D) D)) D) D) (E (J 301 D) D)) D) D) D) D) (E (J 317 D) D)) (E (J 321 D) D)) D) D) (E (J 331 D) D)) D) (E (J 341 D) D)) (E (J 345 D) D)) D) (E (J 355 D) D)) D) D) D) D) D) (E (J 389 D) D)) D) D) D) D) D) (E (J 439 D) D)) (E (J 449 D) D)) D) (E (J 471 D) D)) (E (J 483 D) D)) D) D) D) D) (E (J 561 D) D)) (E (J 581 D) D)) D) D) (E (J 655 D) D)) D) D) (E (J 757 D) D)) D) (E (J 851 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk368 : (State.search 33725 44640 159 2).Closed :=
  checkCertificate_sound cert_chunk368 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk369 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 311 D) D)) D) D) D) D) D) D) (E (J 327 D) D)) D) D) D) D) (E (J 341 D) D)) (E (J 343 D) D)) D) (E (J 349 D) D)) D) D) (E (J 359 D) D)) (E (J 363 D) D)) D) D) (E (J 375 D) D)) D) D) (E (J 387 D) D)) D) D) (E (J 401 D) D)) D) D) D) D) (E (J 431 D) D)) (E (J 437 D) D)) D) D) (E (J 459 D) D)) D) (E (J 475 D) D)) (E (J 483 D) D)) D) (E (J 503 D) D)) D) D) D) D) D) (E (J 577 D) D)) D) D) D) D) D) (E (J 689 D) D)) (E (J 715 D) D)) D) (E (J 773 D) D)) (E (J 805 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk369 : (State.search 31825 42160 191 2).Closed :=
  checkCertificate_sound cert_chunk369 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk370 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 399 D) D)) D) D) D) (E (J 407 D) D)) D) D) (E (J 415 D) D)) D) (E (J 419 D) D)) D) D) (E (J 427 D) D)) D) D) (E (J 435 D) D)) D) D) D) (E (J 447 D) D)) D) D) (E (J 457 D) D)) D) (E (J 463 D) D)) (E (J 467 D) D)) D) D) D) D) (E (J 487 D) D)) D) D) (E (J 499 D) D)) D) D) D) D) D) D) (E (J 535 D) D)) D) (E (J 547 D) D)) (E (J 553 D) D)) D) (E (J 567 D) D)) D) D) D) D) D) D) (E (J 621 D) D)) D) D) D) D) (E (J 671 D) D)) (E (J 683 D) D)) D) (E (J 707 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk370 : (State.search 28975 38440 277 2).Closed :=
  checkCertificate_sound cert_chunk370 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk371 : Certificate := (P (P (P (P (P (P (P (P (S (State.search 475 620 77 3) chunk366) D) (E (J 129 (P (P (P (P (P (P (P (S (State.search 34675 45880 145 2) chunk367) D) D) (E (J 1987 D) D)) (E (J 2505 D) D)) D) D) (E (J 14891 D) D))) (E (J 133 (P (P (P (P (P D D) D) (E (J 3143 D) D)) (E (J 4675 D) D)) D)) D))) (E (J 135 (P (P (P (P (P (P (P (P (P (P (P (S (State.search 33725 44640 159 2) chunk368) (E (J 1061 D) D)) D) D) (E (J 1447 D) D)) (E (J 1661 D) D)) D) D) D) D) (E (J 8151 D) D)) (E (J 54333 D) D))) (E (J 139 (P (P (P D D) D) D)) D))) D) (E (J 153 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 31825 42160 191 2) chunk369) D) D) D) D) (E (J 1049 D) D)) (E (J 1121 D) D)) D) D) (E (J 1431 D) D)) D) D) (E (J 2031 D) D)) D) (E (J 2889 D) D)) D) D) (E (J 8841 D) D)) D)) (E (J 159 D) D))) D) D) (E (J 197 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 28975 38440 277 2) chunk370) D) D) (E (J 749 D) D)) (E (J 765 D) D)) D) D) (E (J 817 D) D)) D) D) (E (J 881 D) D)) D) D) (E (J 961 D) D)) D) D) D) D) (E (J 1141 D) D)) (E (J 1187 D) D)) D) D) (E (J 1361 D) D)) D) (E (J 1515 D) D)) (E (J 1609 D) D)) D) (E (J 1843 D) D)) D) D) D) D) D) (E (J 3463 D) D)) D) D) D) D) D) (E (J 230229 D) D))) (E (J 209 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk371 : (State.search 475 620 61 3).Closed :=
  checkCertificate_sound cert_chunk371 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk372 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 451 D) D)) D) (E (J 455 D) D)) D) D) (E (J 461 D) D)) (E (J 465 D) D)) D) D) D) D) (E (J 477 D) D)) (E (J 479 D) D)) D) D) D) D) (E (J 493 D) D)) D) D) D) (E (J 505 D) D)) D) (E (J 511 D) D)) D) D) D) (E (J 525 D) D)) D) D) (E (J 537 D) D)) D) (E (J 545 D) D)) D) D) (E (J 557 D) D)) D) D) (E (J 571 D) D)) D) D) D) (E (J 591 D) D)) D) D) (E (J 609 D) D)) D) (E (J 621 D) D)) (E (J 627 D) D)) D) D) D) D) (E (J 663 D) D)) D) D) (E (J 687 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk372 : (State.search 28025 37200 327 2).Closed :=
  checkCertificate_sound cert_chunk372 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk373 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 909 D) D)) D) D) D) D) D) (E (J 931 D) D)) (E (J 935 D) D)) D) D) (E (J 947 D) D)) D) D) (E (J 961 D) D)) D) (E (J 969 D) D)) (E (J 973 D) D)) D) D) D) D) (E (J 997 D) D)) D) D) D) D) D) (E (J 1029 D) D)) (E (J 1035 D) D)) D) (E (J 1047 D) D)) D) D) (E (J 1065 D) D)) D) D) (E (J 1083 D) D)) (E (J 1089 D) D)) D) D) (E (J 1111 D) D)) D) D) (E (J 1131 D) D)) D) D) D) D) (E (J 1171 D) D)) D) D) (E (J 1197 D) D)) (E (J 1205 D) D)) D) D) (E (J 1233 D) D)) D) D) (E (J 1263 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk373 : (State.search 25175 33480 557 2).Closed :=
  checkCertificate_sound cert_chunk373 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk374 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 25175 33480 557 2) chunk373) D) D) D) D) (E (J 1317 D) D)) D) D) (E (J 1353 D) D)) D) D) D) D) D) D) D) D) (E (J 1481 D) D)) (E (J 1497 D) D)) D) D) D) D) D) (E (J 1605 D) D)) D) D) (E (J 1669 D) D)) D) (E (J 1713 D) D)) D) D) D) (E (J 1815 D) D)) D) (E (J 1873 D) D)) D) D) D) (E (J 2001 D) D)) D) D) D) D) D) (E (J 2241 D) D)) D) (E (J 2337 D) D)) (E (J 2389 D) D)) D) (E (J 2503 D) D)) D) D) D) (E (J 2773 D) D)) D) D) (E (J 3025 D) D)) D) (E (J 3225 D) D)) D) D) (E (J 3591 D) D)) (E (J 3733 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk374 : (State.search 25175 33480 431 2).Closed :=
  checkCertificate_sound cert_chunk374 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk375 : Certificate := (P (P (P (P (S (State.search 475 620 61 3) chunk371) (E (J 223 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 28025 37200 327 2) chunk372) D) D) D) D) (E (J 757 D) D)) D) (E (J 781 D) D)) (E (J 793 D) D)) D) (E (J 821 D) D)) D) D) D) D) D) D) (E (J 941 D) D)) D) D) D) D) (E (J 1061 D) D)) (E (J 1089 D) D)) D) (E (J 1153 D) D)) D) D) (E (J 1271 D) D)) (E (J 1315 D) D)) D) D) (E (J 1481 D) D)) D) D) (E (J 1703 D) D)) D) D) (E (J 2023 D) D)) D) D) D) D) (E (J 3035 D) D)) (E (J 3391 D) D)) D) D) (E (J 5329 D) D)) D) (E (J 8851 D) D)) (E (J 13391 D) D)) D)) (E (J 237 D) D))) D) D) (E (J 385 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 25175 33480 431 2) chunk374) D) D) D) D) (E (J 4699 D) D)) (E (J 4963 D) D)) D) D) D) D) (E (J 6979 D) D)) D) D) D) (E (J 10569 D) D)) D) (E (J 14377 D) D)) D) D) D) (E (J 55935 D) D)) D)) (E (J 445 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk375 : (State.search 475 620 53 3).Closed :=
  checkCertificate_sound cert_chunk375 _ (by decide +kernel)

end OddValuation17
