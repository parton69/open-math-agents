import OddValuation17.Certificate109

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk880 : Certificate := (P (P (P (P (P (S (State.search 19943 25992 107 3) chunk879) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) (E (J 155 D) D)) D) D) D) D) (E (J 167 D) D)) (E (J 171 D) D)) D) D) (E (J 181 D) D)) D) (E (J 189 D) D)) D) D) D) D) D) D) (E (J 233 D) D)) D) (E (J 251 D) D)) (E (J 263 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 157 D) D)) (E (J 161 D) D)) D) D) D) D) (E (J 173 D) D)) (E (J 177 D) D)) D) D) (E (J 187 D) D)) D) (E (J 197 D) D)) D) D) D) D) D) D) (E (J 243 D) D)) D) (E (J 263 D) D)) (E (J 275 D) D)) D) (E (J 307 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 161 D) D)) D) D) (E (J 169 D) D)) (E (J 171 D) D)) D) D) D) D) (E (J 187 D) D)) (E (J 191 D) D)) D) D) (E (J 203 D) D)) D) (E (J 213 D) D)) D) D) D) D) D) D) (E (J 269 D) D)) D) (E (J 295 D) D)) (E (J 311 D) D)) D) (E (J 349 D) D)) (E (J 375 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk880 : (State.search 19943 25992 97 3).Closed :=
  checkCertificate_sound cert_chunk880 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk881 : Certificate := (P (P (P (P (P (P (P (S (State.search 19943 25992 97 3) chunk880) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 191 D) D)) D) D) (E (J 199 D) D)) (E (J 203 D) D)) D) D) D) D) (E (J 225 D) D)) (E (J 231 D) D)) D) D) (E (J 249 D) D)) D) (E (J 265 D) D)) D) D) D) D) D) D) (E (J 359 D) D)) D) (E (J 405 D) D)) (E (J 435 D) D)) D) (E (J 515 D) D)) (E (J 573 D) D)) D) (E (J 745 D) D)) D) D) D) D)) D) D) (E (J 91 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 213 D) D)) D) D) (E (J 225 D) D)) D) D) (E (J 237 D) D)) (E (J 243 D) D)) D) D) D) D) (E (J 275 D) D)) (E (J 283 D) D)) D) D) (E (J 313 D) D)) D) (E (J 339 D) D)) D) D) D) D) D) D) (E (J 503 D) D)) D) (E (J 601 D) D)) (E (J 669 D) D)) D) (E (J 881 D) D)) (E (J 1059 D) D)) D) (E (J 1855 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk881 : (State.search 19943 25992 83 3).Closed :=
  checkCertificate_sound cert_chunk881 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk882 : Certificate := (P (P (P (P (P (S (State.search 19943 25992 83 3) chunk881) D) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 237 D) D)) D) (E (J 245 D) D)) D) D) (E (J 259 D) D)) D) D) (E (J 277 D) D)) (E (J 285 D) D)) D) D) D) D) (E (J 331 D) D)) (E (J 341 D) D)) D) D) (E (J 385 D) D)) D) (E (J 425 D) D)) D) D) D) D) D) D) (E (J 723 D) D)) D) (E (J 943 D) D)) (E (J 1123 D) D)) D) (E (J 1883 D) D)) (E (J 2937 D) D)) D)) D)) D) D) (E (J 107 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 293 D) D)) D) D) (E (J 313 D) D)) D) (E (J 327 D) D)) D) D) (E (J 355 D) D)) D) D) (E (J 389 D) D)) (E (J 403 D) D)) D) D) D) D) (E (J 501 D) D)) (E (J 527 D) D)) D) D) (E (J 641 D) D)) D) (E (J 755 D) D)) D) D) D) D) D) D) (E (J 2815 D) D)) D) (E (J 29983 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk882 : (State.search 19943 25992 73 3).Closed :=
  checkCertificate_sound cert_chunk882 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk883 : Certificate := (P (P (P (S (State.search 19943 25992 73 3) chunk882) (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 331 D) D)) D) D) (E (J 355 D) D)) D) (E (J 375 D) D)) D) D) (E (J 411 D) D)) D) D) (E (J 457 D) D)) (E (J 477 D) D)) D) D) D) D) (E (J 619 D) D)) (E (J 661 D) D)) D) D) (E (J 847 D) D)) D) (E (J 1061 D) D)) D) D) D) D) D) D)) D)) D) (E (J 125 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 455 D) D)) D) D) (E (J 503 D) D)) D) (E (J 543 D) D)) D) D) (E (J 621 D) D)) D) D) (E (J 737 D) D)) (E (J 789 D) D)) D) D) D) D) (E (J 1269 D) D)) (E (J 1463 D) D)) D) D) (E (J 2843 D) D)) D) (E (J 8831 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk883 : (State.search 19943 25992 67 3).Closed :=
  checkCertificate_sound cert_chunk883 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk884 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) D) D) D) D)) (E (P (P (P (P (P D D) D) D) D) (E (J 307 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 287 D) D)) (E (J 293 D) D)) D) D) D) D) (E (J 343 D) D)) (E (J 355 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 307 D) D)) (E (J 317 D) D)) D) D) D) D) (E (J 373 D) D)) (E (J 387 D) D)) D) D) (E (J 445 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 395 D) D)) D) D) (E (J 439 D) D)) (E (J 455 D) D)) D) D) D) D) (E (J 583 D) D)) (E (J 621 D) D)) D) D) (E (J 783 D) D)) D) (E (J 963 D) D)) D) D) D) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk884 : (State.search 16709 21888 113 3).Closed :=
  checkCertificate_sound cert_chunk884 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk885 : Certificate := (P (P (P (P (P (S (State.search 16709 21888 113 3) chunk884) D) (E (J 115 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 453 D) D)) D) D) (E (J 511 D) D)) (E (J 535 D) D)) D) D) D) D) (E (J 719 D) D)) (E (J 777 D) D)) D) D) (E (J 1047 D) D)) D) (E (J 1397 D) D)) D) D) D) D) D)) D)) (E (J 117 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 489 D) D)) D) D) (E (J 559 D) D)) (E (J 587 D) D)) D) D) D) D) (E (J 819 D) D)) (E (J 895 D) D)) D) D) (E (J 1275 D) D)) D) (E (J 1833 D) D)) D) D) D) D)) D)) D) (E (J 123 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 523 D) D)) D) D) (E (J 595 D) D)) D) D) (E (J 699 D) D)) (E (J 745 D) D)) D) D) D) D) (E (J 1161 D) D)) (E (J 1321 D) D)) D) D) (E (J 2355 D) D)) D) (E (J 5377 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk885 : (State.search 16709 21888 103 3).Closed :=
  checkCertificate_sound cert_chunk885 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk886 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 16709 21888 103 3) chunk885) (E (J 127 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 581 D) D)) D) D) (E (J 671 D) D)) D) D) (E (J 807 D) D)) (E (J 869 D) D)) D) D) D) D) (E (J 1491 D) D)) (E (J 1767 D) D)) D) D) (E (J 4271 D) D)) D)) D)) D) (E (J 133 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 683 D) D)) D) (E (J 759 D) D)) D) D) (E (J 921 D) D)) D) D) (E (J 1199 D) D)) (E (J 1341 D) D)) D) D) D) D) (E (J 3759 D) D)) (E (J 6181 D) D)) D)) D)) D) D) D) (E (J 151 (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 1825 D) D)) D) (E (J 2491 D) D)) D) D) (E (J 5933 D) D)) D) D)) D)) D) D) (E (J 173 (P D D)) D)) D) (E (J 195 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk886 : (State.search 16709 21888 79 3).Closed :=
  checkCertificate_sound cert_chunk886 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk887 : Certificate := (P (P (P (P (P (S (State.search 539 684 41 4) chunk878) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (S (State.search 19943 25992 67 3) chunk883) D) D) (E (J 153 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 999 D) D)) (E (J 1063 D) D)) D) D) (E (J 1337 D) D)) D) D) (E (J 1849 D) D)) D) (E (J 2533 D) D)) D) D) (E (J 6183 D) D)) D)) D)) (E (J 167 (P (P (P (P (P (P (P (P (P D D) D) (E (J 2199 D) D)) (E (J 2541 D) D)) D) D) (E (J 4983 D) D)) D) D)) D)) D) D) (E (J 243 D) D)) D) D) (E (J 581 D) (E (J 783 D) D))) D)) (E (J 43 (P (P (P (P (P D (E (J 295 D) D)) D) D) (E (J 991 D) D)) D)) D))) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (S (State.search 16709 21888 79 3) chunk886) D) D) (E (J 243 D) D)) (E (J 269 D) D)) D) (E (J 347 D) D)) D) D) (E (J 697 D) D)) (E (J 1129 D) D)) D)) (E (J 59 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk887 : (State.search 539 684 31 4).Closed :=
  checkCertificate_sound cert_chunk887 _ (by decide +kernel)

end OddValuation17
