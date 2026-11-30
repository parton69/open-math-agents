import OddValuation17.Certificate131

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1056 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 419 D) D)) D) D) (E (J 427 D) D)) D) D) D) D) D) D) (E (J 453 D) D)) D) (E (J 463 D) D)) (E (J 467 D) D)) D) (E (J 477 D) D)) D) D) D) D) D) D) (E (J 515 D) D)) D) D) D) D) (E (J 547 D) D)) (E (J 555 D) D)) D) (E (J 571 D) D)) D) D) (E (J 599 D) D)) (E (J 609 D) D)) D) D) (E (J 643 D) D)) D) D) (E (J 681 D) D)) D) D) (E (J 727 D) D)) D) D) D) D) (E (J 827 D) D)) (E (J 851 D) D)) D) D) (E (J 935 D) D)) D) (E (J 1007 D) D)) (E (J 1047 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1056 : (State.search 184585 244800 227 2).Closed :=
  checkCertificate_sound cert_chunk1056 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1057 : Certificate := (P (P (P (P (P (S (State.search 2755 3600 71 3) chunk1055) D) (E (J 185 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 184585 244800 227 2) chunk1056) D) (E (J 1141 D) D)) D) D) D) D) D) (E (J 1607 D) D)) D) D) D) D) D) (E (J 2957 D) D)) (E (J 3481 D) D)) D) (E (J 5475 D) D)) (E (J 7773 D) D)) D) D)) (E (J 193 D) D))) D) D) (E (J 255 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 929 D) D)) D) (E (J 957 D) D)) (E (J 973 D) D)) D) D) D) D) (E (J 1061 D) D)) D) D) (E (J 1125 D) D)) D) D) D) D) D) D) (E (J 1323 D) D)) D) (E (J 1397 D) D)) (E (J 1439 D) D)) D) (E (J 1531 D) D)) D) D) D) D) D) D) (E (J 2007 D) D)) D) D) D) D) (E (J 2647 D) D)) (E (J 2835 D) D)) D) (E (J 3315 D) D)) D) D) (E (J 4505 D) D)) (E (J 5139 D) D)) D) D) (E (J 9083 D) D)) D) D) (E (J 46175 D) D))) (E (J 273 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1057 : (State.search 2755 3600 61 3).Closed :=
  checkCertificate_sound cert_chunk1057 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1058 : Certificate := (E (J 49 (P (P (P (P (P (S (State.search 2755 3600 61 3) chunk1057) (E (J 297 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 1733 D) D)) D) D) (E (J 1887 D) D)) D) (E (J 2011 D) D)) (E (J 2079 D) D)) D) D) D) D) (E (J 2527 D) D)) D) D) (E (J 2923 D) D)) D) D) D) D) D) D) (E (J 4785 D) D)) D) (E (J 5925 D) D)) (E (J 6743 D) D)) D) (E (J 9387 D) D)) D) D) D) D)) (E (J 323 D) D))) D) D) (E (J 677 D) (E (J 889 D) D))) D)) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 125 D) D)) D) D) (E (J 141 D) D)) D) (E (J 153 D) D)) D) D) (E (J 183 D) D)) (E (J 197 D) D)) D) (E (J 237 D) D)) D) D) (E (J 361 D) D)) (E (J 451 D) D)) D) D) (E (J 3077 D) D))) (E (J 51 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1058 : (State.power 95 120 29 1 3).Closed :=
  checkCertificate_sound cert_chunk1058 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1059 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 313 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 323 D) D)) (E (J 327 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 331 D) D)) (E (J 335 D) D)) D) D) (E (J 349 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 337 D) D)) (E (J 341 D) D)) D) D) (E (J 353 D) D)) D) (E (J 363 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 345 D) D)) (E (J 349 D) D)) D) D) (E (J 363 D) D)) D) (E (J 373 D) D)) (E (J 379 D) D)) D) D)) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 357 D) D)) D) D) D) D) (E (J 379 D) D)) (E (J 383 D) D)) D) D) (E (J 401 D) D)) D) (E (J 413 D) D)) (E (J 419 D) D)) D) (E (J 433 D) D)) D) D) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1059 : (State.search 2185 2880 211 3).Closed :=
  checkCertificate_sound cert_chunk1059 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1060 : Certificate := (P (P (P (P (P (P (P (S (State.search 2185 2880 211 3) chunk1059) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 383 D) D)) D) D) (E (J 397 D) D)) D) D) D) D) (E (J 425 D) D)) (E (J 431 D) D)) D) D) (E (J 451 D) D)) D) (E (J 467 D) D)) (E (J 475 D) D)) D) (E (J 495 D) D)) D) D) D) D) D) (E (J 565 D) D)) D) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 389 D) D)) D) D) (E (J 405 D) D)) D) D) D) D) (E (J 433 D) D)) (E (J 441 D) D)) D) D) (E (J 463 D) D)) D) (E (J 479 D) D)) (E (J 487 D) D)) D) (E (J 507 D) D)) D) D) D) D) D) (E (J 583 D) D)) D) D) D) D) D) (E (J 697 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1060 : (State.search 2185 2880 197 3).Closed :=
  checkCertificate_sound cert_chunk1060 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1061 : Certificate := (P (P (P (S (State.search 2185 2880 197 3) chunk1060) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 407 D) D)) D) D) (E (J 423 D) D)) D) D) D) D) (E (J 455 D) D)) (E (J 461 D) D)) D) D) (E (J 485 D) D)) D) (E (J 503 D) D)) (E (J 513 D) D)) D) (E (J 535 D) D)) D) D) D) D) D) (E (J 621 D) D)) D) D) D) D) D) (E (J 753 D) D)) (E (J 783 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 401 D) D)) D) D) (E (J 415 D) D)) D) D) (E (J 433 D) D)) D) D) D) D) (E (J 465 D) D)) (E (J 473 D) D)) D) D) (E (J 499 D) D)) D) (E (J 519 D) D)) (E (J 529 D) D)) D) (E (J 551 D) D)) D) D) D) D) D) (E (J 641 D) D)) D) D) D) D) D) (E (J 785 D) D)) (E (J 817 D) D)) D) (E (J 895 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1061 : (State.search 2185 2880 191 3).Closed :=
  checkCertificate_sound cert_chunk1061 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1062 : Certificate := (P (P (P (P (P (P (S (State.search 2185 2880 191 3) chunk1061) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 453 D) D)) D) D) (E (J 473 D) D)) D) D) (E (J 495 D) D)) D) D) D) D) (E (J 537 D) D)) (E (J 549 D) D)) D) D) (E (J 583 D) D)) D) (E (J 609 D) D)) (E (J 623 D) D)) D) (E (J 655 D) D)) D) D) D) D) D) (E (J 787 D) D)) D) D) D) D) D) (E (J 1015 D) D)) (E (J 1069 D) D)) D) (E (J 1205 D) D)) (E (J 1289 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 449 D) D)) D) D) (E (J 467 D) D)) D) D) (E (J 487 D) D)) D) D) (E (J 509 D) D)) D) D) D) D) (E (J 557 D) D)) (E (J 567 D) D)) D) D) (E (J 605 D) D)) D) (E (J 633 D) D)) (E (J 649 D) D)) D) (E (J 683 D) D)) D) D) D) D) D) (E (J 827 D) D)) D) D) D) D) D) (E (J 1081 D) D)) (E (J 1145 D) D)) D) (E (J 1301 D) D)) (E (J 1399 D) D)) D) D) D) D) (E (J 2341 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1062 : (State.search 2185 2880 179 3).Closed :=
  checkCertificate_sound cert_chunk1062 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1063 : Certificate := (P (P (P (P (P (P (S (State.search 2185 2880 179 3) chunk1062) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 485 D) D)) (E (J 491 D) D)) D) D) (E (J 513 D) D)) D) D) (E (J 537 D) D)) D) D) (E (J 565 D) D)) D) D) D) D) (E (J 623 D) D)) (E (J 637 D) D)) D) D) (E (J 683 D) D)) D) (E (J 721 D) D)) (E (J 741 D) D)) D) (E (J 787 D) D)) D) D) D) D) D) (E (J 983 D) D)) D) D) D) D) D) (E (J 1367 D) D)) (E (J 1469 D) D)) D) (E (J 1735 D) D)) (E (J 1915 D) D)) D) D) D) D) (E (J 4269 D) D)) (E (J 5785 D) D)) D) D) D)) D) D) (E (J 179 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 539 D) D)) (E (J 547 D) D)) D) D) (E (J 573 D) D)) D) D) (E (J 605 D) D)) D) D) (E (J 639 D) D)) D) D) D) D) (E (J 715 D) D)) (E (J 733 D) D)) D) D) (E (J 797 D) D)) D) (E (J 847 D) D)) (E (J 875 D) D)) D) (E (J 941 D) D)) D) D) D) D) D) (E (J 1235 D) D)) D) D) D) D) D) (E (J 1905 D) D)) (E (J 2109 D) D)) D) (E (J 2707 D) D)) (E (J 3169 D) D)) D) D) D) D) (E (J 35981 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1063 : (State.search 2185 2880 167 3).Closed :=
  checkCertificate_sound cert_chunk1063 _ (by decide +kernel)

end OddValuation17
