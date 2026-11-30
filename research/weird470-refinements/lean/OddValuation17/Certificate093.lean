import OddValuation17.Certificate092

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk744 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 335 D) D)) D) D) D) D) D) D) (E (J 351 D) D)) D) (E (J 357 D) D)) (E (J 359 D) D)) D) (E (J 365 D) D)) D) D) D) D) D) D) (E (J 387 D) D)) D) D) D) D) (E (J 405 D) D)) (E (J 409 D) D)) D) (E (J 417 D) D)) D) D) (E (J 433 D) D)) (E (J 437 D) D)) D) D) (E (J 455 D) D)) D) D) (E (J 473 D) D)) D) D) (E (J 495 D) D)) D) D) D) D) (E (J 539 D) D)) (E (J 549 D) D)) D) D) (E (J 583 D) D)) D) (E (J 611 D) D)) (E (J 625 D) D)) D) (E (J 657 D) D)) D) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk744 : (State.search 147763 195840 215 2).Closed :=
  checkCertificate_sound cert_chunk744 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk745 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 361 D) D)) D) (E (J 367 D) D)) (E (J 369 D) D)) D) D) D) D) (E (J 381 D) D)) D) D) (E (J 389 D) D)) D) D) D) D) D) D) (E (J 409 D) D)) D) (E (J 417 D) D)) (E (J 419 D) D)) D) (E (J 427 D) D)) D) D) D) D) D) D) (E (J 457 D) D)) D) D) D) D) (E (J 485 D) D)) (E (J 491 D) D)) D) (E (J 503 D) D)) D) D) (E (J 525 D) D)) (E (J 531 D) D)) D) D) (E (J 557 D) D)) D) D) (E (J 585 D) D)) D) D) (E (J 619 D) D)) D) D) D) D) (E (J 689 D) D)) (E (J 707 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk745 : (State.search 141911 188160 239 2).Closed :=
  checkCertificate_sound cert_chunk745 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk746 : Certificate := (P (P (P (P (P (S (State.search 1463 1920 107 3) chunk742) D) (E (J 161 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 150689 199680 203 2) chunk743) D) (E (J 853 D) D)) (E (J 891 D) D)) D) (E (J 983 D) D)) (E (J 1039 D) D)) D) D) D) D) (E (J 1483 D) D)) (E (J 1631 D) D)) D) D) (E (J 2379 D) D)) D) D) (E (J 4673 D) D)) D) (E (J 14731 D) D))) D)) (E (J 165 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 147763 195840 215 2) chunk744) D) (E (J 789 D) D)) D) D) D) D) D) (E (J 1019 D) D)) (E (J 1075 D) D)) D) (E (J 1211 D) D)) (E (J 1295 D) D)) D) D) D) D) (E (J 2065 D) D)) (E (J 2365 D) D)) D) D) (E (J 4347 D) D)) D) D) (E (J 42457 D) D))) D)) D) (E (J 177 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 141911 188160 239 2) chunk745) D) D) (E (J 765 D) D)) D) (E (J 811 D) D)) (E (J 837 D) D)) D) (E (J 897 D) D)) D) D) D) D) D) (E (J 1161 D) D)) D) D) D) D) D) (E (J 1733 D) D)) (E (J 1899 D) D)) D) (E (J 2371 D) D)) (E (J 2721 D) D)) D) D) D) D) (E (J 12521 D) D)) (E (J 54139 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk746 : (State.search 1463 1920 97 3).Closed :=
  checkCertificate_sound cert_chunk746 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk747 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 475 D) D)) D) D) (E (J 483 D) D)) D) (E (J 491 D) D)) D) D) (E (J 501 D) D)) D) D) (E (J 511 D) D)) D) D) D) (E (J 529 D) D)) D) D) (E (J 541 D) D)) D) (E (J 551 D) D)) (E (J 557 D) D)) D) D) D) D) (E (J 585 D) D)) D) D) (E (J 603 D) D)) D) D) D) D) D) D) (E (J 657 D) D)) D) (E (J 673 D) D)) (E (J 683 D) D)) D) (E (J 703 D) D)) D) D) D) D) D) D) (E (J 789 D) D)) D) D) D) D) (E (J 873 D) D)) (E (J 893 D) D)) D) (E (J 935 D) D)) D) D) (E (J 1011 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk747 : (State.search 130207 172800 271 2).Closed :=
  checkCertificate_sound cert_chunk747 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk748 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 737 D) D)) D) D) D) (E (J 767 D) D)) D) D) (E (J 791 D) D)) D) (E (J 809 D) D)) D) D) (E (J 839 D) D)) D) D) (E (J 871 D) D)) D) D) D) (E (J 919 D) D)) D) D) (E (J 961 D) D)) D) (E (J 991 D) D)) (E (J 1007 D) D)) D) D) D) D) (E (J 1103 D) D)) D) D) (E (J 1171 D) D)) D) D) D) D) D) D) (E (J 1387 D) D)) D) (E (J 1471 D) D)) (E (J 1515 D) D)) D) (E (J 1619 D) D)) D) D) D) D) D) D) (E (J 2161 D) D)) D) D) D) D) (E (J 2919 D) D)) (E (J 3149 D) D)) D) (E (J 3755 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk748 : (State.search 121429 161280 277 2).Closed :=
  checkCertificate_sound cert_chunk748 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk749 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 1463 1920 97 3) chunk746) D) D) D) (E (J 213 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 130207 172800 271 2) chunk747) (E (J 1039 D) D)) D) D) (E (J 1139 D) D)) D) D) (E (J 1267 D) D)) D) D) (E (J 1435 D) D)) D) D) D) D) (E (J 1879 D) D)) (E (J 2011 D) D)) D) D) (E (J 2563 D) D)) D) (E (J 3169 D) D)) (E (J 3609 D) D)) D) (E (J 5039 D) D)) D) D) D) D)) D)) D) D) (E (J 257 (P (P (P (P (P (P (P (P (P (S (State.search 121429 161280 277 2) chunk748) D) D) (E (J 5359 D) D)) (E (J 6279 D) D)) D) D) (E (J 13377 D) D)) D) D)) (E (J 267 D) D))) D) (E (J 305 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 1287 D) D)) D) (E (J 1331 D) D)) D) D) D) (E (J 1429 D) D)) D) D) (E (J 1515 D) D)) D) (E (J 1581 D) D)) D) D) (E (J 1695 D) D)) D) D) (E (J 1831 D) D)) D) D) D) (E (J 2059 D) D)) D) D) (E (J 2281 D) D)) D) (E (J 2463 D) D)) (E (J 2567 D) D)) D) D) D) D) (E (J 3287 D) D)) D) D) (E (J 3989 D) D)) D) D) D) D) D) D) (E (J 8501 D) D)) D) (E (J 12913 D) D)) (E (J 17557 D) D)) D) (E (J 65795 D) D))) (E (J 321 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk749 : (State.search 1463 1920 79 3).Closed :=
  checkCertificate_sound cert_chunk749 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk750 : Certificate := (P (P (P (P (P (S (State.search 77 96 29 4) chunk722) D) D) (E (J 39 (P (P (P (S (State.search 1771 2304 47 3) chunk731) D) (E (J 627 D) (E (J 941 D) D))) (E (J 2073 D) D))) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 40733 53088 73 3) chunk733) (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 661 D) D)) D) D) (E (J 847 D) D)) D) (E (J 1063 D) D)) D) D) D) D) D) D)) D)) D) (E (J 125 (P (P (P (P (P (P (P D (E (J 1271 D) D)) (E (J 1465 D) D)) D) D) (E (J 2857 D) D)) D) (E (J 8969 D) D))) D)) D) D) (E (J 153 D) D)) (E (J 167 D) D)) D) D) (E (J 243 D) D)) D) D) (E (J 581 D) D)) D)) (E (J 43 (P (P (P (P D D) D) (E (J 609 D) D)) D)) D)))) D) (E (J 61 (P (P (P (P (P (P (P (P (S (State.search 1463 1920 79 3) chunk749) D) D) (E (J 445 D) (E (J 485 D) D))) (E (J 537 D) (E (J 599 D) D))) D) (E (J 969 D) (E (J 1231 D) D))) D) D)) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 225 D) D)) D) (E (J 243 D) D)) (E (J 253 D) D)) D) (E (J 279 D) D)) (E (J 295 D) D)) D) (E (J 337 D) D)) D) D) D) (E (J 487 D) D)) D) D) (E (J 803 D) D)) D) (E (J 1563 D) D)) D)) (E (J 75 D) (E (J 75 D) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk750 : (State.search 77 96 19 4).Closed :=
  checkCertificate_sound cert_chunk750 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk751 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 371 D) D)) D) D) D)) (E (P (P (P (P D (E (J 375 D) D)) D) D) (E (J 387 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 387 D) D)) D) D) (E (J 399 D) D)) (E (J 403 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 389 D) D)) (E (J 393 D) D)) D) (E (J 401 D) D)) D) D) (E (J 413 D) D)) (E (J 419 D) D)) D) D) (E (J 433 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 403 D) D)) (E (J 407 D) D)) D) (E (J 415 D) D)) D) D) (E (J 431 D) D)) (E (J 435 D) D)) D) D) (E (J 453 D) D)) D) D) (E (J 471 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk751 : (State.search 1309 1728 251 3).Closed :=
  checkCertificate_sound cert_chunk751 _ (by decide +kernel)

end OddValuation17
